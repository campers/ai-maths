# Statement comparison for the sumset example

[Statement](Challenge.lean.txt) · [Proof](Solution.lean.txt) · [Kernel output](all.log) · [Axioms](audit.log)

These local logs cover one statement. Temporary directory prefixes were removed. Lean 4.37.1 used cached dependencies. The comparison used local exports on macOS. The kernel replay ran with sandboxing disabled.

| Input to comparison | con-ron | con-leche |
|---|---|---|
| Unmodified target | [Accepted](Statement-con-ron.log) | [Accepted](Statement-con-leche.log) |
| Both denominators changed to 6 | [Type mismatch](Control-con-ron.log) | [Type mismatch](Control-con-leche.log) |

The two direct comparisons use an isolated axiom for the question only. The solution imports no question file. The deliberate placeholder in the separate Challenge is for Lake Comparator.

To repeat the direct test in a fresh checkout of the palomar-sumset branch, use Bash with Elan installed. Run the normal Lake comparator separately from a clean checkout.

```bash
set -eu
lake exe cache get
lake build +Solution
target=ExactSums.common_obstruction
lake env leanexport Solution -- "$target" > solution.ndjson
sed -E 's/public theorem/public axiom/;s/ :=$//;/by sorry/d' Challenge.lean > Statement.lean
sed 's|) / 7|) / 6|g' Statement.lean > Control.lean
for name in Statement Control; do
  lake env lean -o ".lake/build/lib/lean/$name.olean" "$name.lean"
  lake env leanexport "$name" -- "$target" > "$name.ndjson"
  for tool in con-ron con-leche; do
    log="$name-$tool.log"
    if lake env "$tool" --verified --jobs=4 --compare "$name.ndjson" solution.ndjson > "$log" 2>&1; then
      test "$name" = Statement
      grep -F "$target justified by the solution" "$log"
    else
      test "$name" = Control
      grep -F "$target is not justified by the solution" "$log"
    fi
  done
done
```
