#!/usr/bin/env bash
# Palomar dual-kernel acceptance bar (Lean 4.34.1 + lean4export + comparator + nanoda + landrun).
# Verifies that every Solution theorem in comparator.json matches its trusted Challenge statement,
# depends only on [propext, Quot.sound, Classical.choice], and replays in the independent Rust kernel nanoda.
set -euo pipefail

COMPARATOR_COMMIT="${COMPARATOR_COMMIT:-d03acab154d269c06e60e4de7e4cc85deebff94b}"
LEAN4EXPORT_COMMIT="${LEAN4EXPORT_COMMIT:-076e8e57707e813375e8f9da8bf989799ace9680}"
NANODA_REPO="${NANODA_REPO:-https://github.com/ammkrn/nanoda_lib.git}"
NANODA_COMMIT="${NANODA_COMMIT:-0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929}"
LANDRUN_COMMIT="${LANDRUN_COMMIT:-811cfff51ceaf3d9843708aa6d22e9b84ccac8b4}"
TOOLS_DIR="${TOOLS_DIR:-$HOME/.cache/lean-ci-tools}"
LOG_DIR="${LOG_DIR:-$PWD/.lake/comparator-logs}"

die() { echo "error: $*" >&2; exit 1; }

[ -f lean-toolchain ] || die "run this from a project directory containing lean-toolchain"
for tool in git go cargo jq lean lake; do
  command -v "$tool" >/dev/null 2>&1 || die "$tool is required"
done

toolchain="$(tr -d '[:space:]' < lean-toolchain)"
tags=("v${toolchain#*:v}")
patch_zero=""
if [[ "$toolchain" =~ ^(.*:v[0-9]+\.[0-9]+)\.[1-9][0-9]*$ ]]; then
  patch_zero="${BASH_REMATCH[1]}.0"
  tags+=("v${patch_zero#*:v}")
fi
if [ -z "${LEAN4EXPORT_COMMIT:-}" ]; then
  for tag in "${tags[@]}"; do
    refs="$(git ls-remote https://github.com/leanprover/lean4export "refs/tags/$tag" "refs/tags/$tag^{}")"
    LEAN4EXPORT_COMMIT="$(awk -v t="refs/tags/$tag^{}" '$2==t {print $1}' <<<"$refs")"
    [ -n "$LEAN4EXPORT_COMMIT" ] || LEAN4EXPORT_COMMIT="$(awk -v t="refs/tags/$tag" '$2==t {print $1}' <<<"$refs")"
    [ -z "$LEAN4EXPORT_COMMIT" ] || break
  done
  [ -n "$LEAN4EXPORT_COMMIT" ] || die "leanprover/lean4export has no release for toolchain $toolchain"
fi

shopt -s nullglob
configs=(comparator*.json)
shopt -u nullglob
[ "${#configs[@]}" -gt 0 ] || die "no comparator*.json configuration found"
echo "project $(pwd), toolchain $toolchain, configurations: ${configs[*]}"

mkdir -p "$TOOLS_DIR/bin" "$LOG_DIR"

checkout_at() {
  if [ ! -d "$2/.git" ]; then
    git clone --quiet --filter=blob:none "$1" "$2"
  fi
  if [ "$(git -C "$2" rev-parse HEAD)" != "$3" ]; then
    git -C "$2" remote set-url origin "$1"
    git -C "$2" fetch --quiet --depth 1 origin "$3"
  fi
  git -C "$2" checkout --quiet --force --detach "$3"
}

echo "== comparator @ $COMPARATOR_COMMIT"
checkout_at https://github.com/leanprover/comparator.git "$TOOLS_DIR/comparator" "$COMPARATOR_COMMIT"
(cd "$TOOLS_DIR/comparator" && lake build comparator)
comparator_bin="$TOOLS_DIR/comparator/.lake/build/bin/comparator"

echo "== lean4export @ $LEAN4EXPORT_COMMIT"
checkout_at https://github.com/leanprover/lean4export.git "$TOOLS_DIR/lean4export" "$LEAN4EXPORT_COMMIT"
export_toolchain="$(tr -d '[:space:]' < "$TOOLS_DIR/lean4export/lean-toolchain")"
if [ "$export_toolchain" = "$toolchain" ]; then
  (cd "$TOOLS_DIR/lean4export" && lake build lean4export)
elif [ -n "$patch_zero" ] && [ "$export_toolchain" = "$patch_zero" ]; then
  (cd "$TOOLS_DIR/lean4export" && lake "+$toolchain" build lean4export)
else
  die "lean4export $LEAN4EXPORT_COMMIT targets $export_toolchain but the project uses $toolchain"
fi
lean4export_bin="$TOOLS_DIR/lean4export/.lake/build/bin/lean4export"

echo "== nanoda_lib @ $NANODA_COMMIT"
checkout_at "$NANODA_REPO" "$TOOLS_DIR/nanoda" "$NANODA_COMMIT"
cargo build --release --locked --quiet --manifest-path "$TOOLS_DIR/nanoda/Cargo.toml"
nanoda_bin="$TOOLS_DIR/nanoda/target/release/nanoda_bin"

echo "== landrun @ $LANDRUN_COMMIT"
landrun_bin="$TOOLS_DIR/bin/landrun"
if [ ! -x "$landrun_bin" ] || [ "$(cat "$landrun_bin.commit" 2>/dev/null)" != "$LANDRUN_COMMIT" ]; then
  GOBIN="$TOOLS_DIR/bin" CGO_ENABLED=0 go install "github.com/zouuup/landrun/cmd/landrun@$LANDRUN_COMMIT"
  echo "$LANDRUN_COMMIT" > "$landrun_bin.commit"
fi

for bin in "$comparator_bin" "$lean4export_bin" "$nanoda_bin" "$landrun_bin"; do
  [ -x "$bin" ] || die "missing tool $bin"
done

lean_prefix="$(lean --print-prefix)"
export PATH="$lean_prefix/bin:$PATH"
export COMPARATOR_LANDRUN="$landrun_bin"
export COMPARATOR_LEAN4EXPORT="$lean4export_bin"
export COMPARATOR_NANODA="$nanoda_bin"
export LEAN_ABORT_ON_PANIC=1

failures=0
for cfg in "${configs[@]}"; do
  name="$(tr '/' '_' <<<"${cfg%.json}")"
  log="$LOG_DIR/$name.log"
  jq -e '.permitted_axioms - ["propext", "Quot.sound", "Classical.choice"] == []' "$cfg" >/dev/null \
    || die "$cfg: permitted_axioms must be a subset of propext, Quot.sound, Classical.choice"
  checked_cfg="$LOG_DIR/$name.json"
  jq '.enable_nanoda = true' "$cfg" > "$checked_cfg"

  echo "== comparator $cfg  (log: $log)"
  set +e
  lake env "$comparator_bin" "$checked_cfg" 2>&1 | tee "$log"
  status="${PIPESTATUS[0]}"
  set -e
  if [ "$status" -eq 0 ] && grep -qxF 'Your solution is okay!' "$log"; then
    echo "PASS $cfg"
  else
    echo "::error::comparator did not accept $cfg (exit status $status)"
    failures=$((failures + 1))
  fi
done

[ "$failures" -eq 0 ] || die "$failures comparator configuration(s) not accepted"
echo "All ${#configs[@]} comparator configuration(s) accepted."
