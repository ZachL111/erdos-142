#!/bin/sh
set -eu
cd "$(dirname "$0")"
bin="${LEAN:-lean}"
version=$("$bin" --version)
printf '%s\n' "$version"
case "$version" in
    'Lean (version 4.33.1,'*) ;;
    *) echo 'Lean 4.33.1 is required.' >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for file in Affine.lean Columns.lean Inputs.lean Totals.lean
do
    printf '\n%s\n' "$file"
    if grep -En '(^|[^[:alnum:]_])(admit|sorry|axiom|sorryAx|unsafe|implemented_by|extern|native_decide)([^[:alnum:]_]|$)' "$file"
    then
        echo "Unexpected source token in $file" >&2
        exit 1
    fi
    stem=$(basename "$file" .lean)
    "$bin" -j1 -M512 -o "$tmp/$stem.olean" "$file" >"$tmp/out" 2>&1 || {
        cat "$tmp/out"
        exit 1
    }
    cat "$tmp/out"
    expected=$(grep -c '^#print axioms ' "$file" || :)
    declared=$(grep -c '^theorem ' "$file" || :)
    shown=$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$tmp/out" || :)
    test "$expected" -eq "$declared" && test "$declared" -eq "$shown" || exit 1
    case "$stem" in
        Inputs) test "$declared" -eq 0 ;;
        *) test "$declared" -gt 0 ;;
    esac
    if grep -E 'warning:|depends on axioms:' "$tmp/out" |
          grep -Ev "depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$"
    then
        exit 1
    fi
done
printf '\nChecked the affine rules, the predictor, the seventh column and all six tables.\n'
