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
rows=$(awk -F, '
    NR == 1 { if ($0 != "s,pivot,single,blend") exit 1; next }
    NF != 4 { exit 1 }
    { printf "  ⟨%s, %s, %s, %s⟩%s\n", $1, $2, $3, $4, (NR < 101 ? "," : "") }
    END { if (NR != 101) exit 1 }
' ../witness.csv)
source_rows=$(awk '/^def scales : List Scale := \[/ { show=1; next }
                   show && /^\]/ { exit }
                   show { print }' Parameters.lean)
if [ "$rows" != "$source_rows" ]
then
    echo 'Scale rows differ from witness.csv.' >&2
    exit 1
fi
printf '%s\n' '100 scale rows match witness.csv.'
for file in Algebra.lean Parameters.lean
do
    if grep -En '(^|[^[:alnum:]_])(admit|sorry|axiom|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$file"
    then
        echo "Unexpected source token in $file" >&2
        exit 1
    fi
done

# Run the same parameter declarations in batches to bound kernel memory.
# Each block has the literal shared definitions and a disjoint set of proofs.
check_source_block() {
    count=$1
    result=$("$bin" -j1 -M512 --stdin 2>&1) || {
        printf '%s\n' "$result" >&2
        exit 1
    }
    printf '%s\n' "$result"
    reports=$(printf '%s\n' "$result" | grep -Ec 'depends on axioms:|does not depend on any axioms')
    test "$reports" -eq "$count" || exit 1
    if printf '%s\n' "$result" | grep -E 'warning:|sorryAx|depends on axioms:' |
        grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]'
    then
        exit 1
    fi
}

printf '\nAlgebra.lean\n'
check_source_block 13 < Algebra.lean
printf '\nParameters.lean\n'
test "$(grep -c '^#print axioms ' Parameters.lean)" -eq 16
{
    sed '/^theorem scales_1_to_10 :/,$d' Parameters.lean
    printf 'end Multiscale\n'
} | check_source_block 6

for end in 10 20 30 40 50 60 70 80 90 100
do
    name="scales_$((end-9))_to_$end"
    {
        sed -n '1,/^set_option maxRecDepth /p' Parameters.lean
        sed -n "/^theorem $name :$/,/^#print axioms $name$/p" Parameters.lean
        printf 'end Multiscale\n'
    } | check_source_block 1
done
printf '\nAll selected deductions checked.\n'
