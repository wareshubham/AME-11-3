# Exact certification over an algebraic field

The balanced-cut Gram equations have rational coefficients in the real and imaginary parts of the amplitudes. By real-closed field transfer, an AME existence claim that holds over the reals has a witness with real algebraic coordinates. A finite set of such coordinates shares a primitive real generator. This gives a witness format for any positive existence result, with no bound here on the field degree or the cost of finding a witness.

The separate verifier takes a JSON object with `sites`, `dimension`, `minimal_polynomial`, `isolating_interval`, and `amplitudes`. The polynomial and each field element use coefficients in increasing degree. Integers and rational strings such as `"-1/2"` are accepted. The two rational endpoints must enclose exactly one real root of the irreducible defining polynomial. Each amplitude is a pair of coefficient lists for its real and imaginary parts in that embedding. An empty list encodes zero. Unlisted basis labels have zero amplitude. The input may use an overall normalization factor implicitly. The result reports the exact squared norm and checks every entry of every balanced-cut Gram against that norm.

```json
{
  "sites": 3,
  "dimension": 3,
  "minimal_polynomial": [-1, 0, 2],
  "isolating_interval": ["2/3", "3/4"],
  "amplitudes": {
    "000": [[0, 1], []],
    "100": [[0, 1], []],
    "011": [[0, -1], []],
    "111": [[0, 1], []],
    "222": [[], [1]]
  }
}
```

Run `python research/exact_algebraic.py candidate.json` with SymPy installed. Exit code zero certifies the candidate. Exit code one reports a failing cut and matrix entry. Malformed certificates exit with a usage error. The example is a rotated three-qutrit GHZ control with coefficients outside the existing Eisenstein format. The Eisenstein evaluator remains available for its existing format.
