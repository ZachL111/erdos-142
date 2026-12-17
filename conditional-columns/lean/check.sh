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
for file in Identities.lean Parameters.lean Gains.lean First.lean Last.lean
do
    printf '\n%s\n' "$file"
    if grep -En '(^|[^[:alnum:]_])(admit|sorry|axiom|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$file"
    then
        echo "Unexpected source token in $file" >&2
        exit 1
    fi
    output=$("$bin" -j1 -M512 -o "$tmp/${file%.lean}.olean" "$file" 2>&1) || {
        printf '%s\n' "$output" >&2
        exit 1
    }
    printf '%s\n' "$output"
    expected=$(grep -c '^#print axioms ' "$file")
    declared=$(grep -c "^theorem " "$file")
    test "$expected" -eq "$declared" || exit 1
    actual=$(printf '%s\n' "$output" | grep -Ec 'depends on axioms:|does not depend on any axioms')
    test "$expected" -gt 0 && test "$expected" -eq "$actual" || exit 1
    if printf '%s\n' "$output" | grep -E 'warning:|sorryAx|depends on axioms:' |
        grep -vF -e 'depends on axioms: [propext, Classical.choice, Quot.sound]' -e 'depends on axioms: [propext]'
    then
        exit 1
    fi
done
printf '\nAll selected deductions checked.\n'
