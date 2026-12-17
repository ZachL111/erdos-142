#!/bin/sh
# Run from any directory with Lean 4.33.1 available.
set -eu
cd "$(dirname "$0")"
compiler=${LEAN:-lean}
version=$("$compiler" --version)
printf '%s\n\n' "$version"
case "$version" in
    *"version 4.33.1,"*) ;;
    *) printf '%s\n' 'Lean 4.33.1 is required.' >&2; exit 1 ;;
esac
file=SymmetricQuadraticLift.lean
printf '%s\n' "$file"
if grep -En '(^|[^[:alnum:]_])(admit|sorry|axiom|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$file"; then
    printf '%s\n' 'Unexpected source token.' >&2
    exit 1
fi
out=$("$compiler" -j1 -M460 "$file" 2>&1) || {
    printf '%s\n' "$out" >&2
    exit 1
}
printf '%s\n' "$out"
expected=$(grep -c '^#print axioms ' "$file")
declared=$(grep -c '^theorem ' "$file")
actual=$(printf '%s\n' "$out" | grep -Ec 'does not depend on any axioms$|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound)\]$' || true)
test "$actual" -gt 0 && test "$actual" -eq "$expected" && test "$actual" -eq "$declared" || exit 1
if printf '%s\n' "$out" | grep -Eq 'sorryAx|warning:|Classical\.choice'; then
    exit 1
fi
printf '\n%s declarations checked.\n' "$actual"
