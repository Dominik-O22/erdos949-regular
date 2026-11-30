# Erdős 949 when the continuum is regular

[Erdős 949](https://www.erdosproblems.com/949): let `S ⊆ ℝ` be sum-free (no `a + b = c` in `S`, `a = b` included). Must there be
`A ⊆ ℝ \ S` of cardinality continuum with `A + A ⊆ ℝ \ S`?

`Erdos949Regular.lean` proves: **yes, if the cardinality of the continuum is a regular cardinal**, in particular under CH.
So a negative answer cannot be proved in ZFC. **The case of a singular continuum is not settled here, so the problem itself stays open.**

| Theorem | Statement |
|---|---|
| `erdos_949_of_isRegular` | the statement of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean) under the hypothesis `𝔠.IsRegular` |
| `erdos_949_of_CH` | the same under `𝔠 = ℵ₁` |
| `no_counterexample` | the general form: any rational vector space of regular uncountable cardinality |

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The kernels gruszka and nano-lean accept an export of the two main theorems.
Nobody has refereed the argument besides the author's tools.

## Build

Lean 4.33.1 with Mathlib v4.33.1: `lake exe cache get && lake build`.

## Idea

Let `V` be the vector space, `κ = |V|` regular, "small" = of size `< κ`. Suppose every `A` with `A` and `A + A` off `S` is small.

1. For each `z`, few `b` have `b, b+z ∈ S` but `b + z/2 ∉ S`: otherwise the points `b + z/2` form a large set, since
   `(b + z/2) + (b' + z/2) = b + (b' + z) ∈ S + S`. So over a small subspace `W` closed for these exceptions the fibres
   `{y ∈ W : q(e+y) ∈ S}`, `e ∉ W`, are closed under midpoints.
2. Hence the differences of such a fibre, times `q`, avoid `S`, and few `a` have `a, 2a ∉ S`, `a + l ∈ S`, `r(a − l) ∈ S` (dyadic `r`).
   This gives a midpoint rule between the fibres at scales `q` and `2q`.
3. A pigeonhole on three midpoints shows `q(f + f') ∉ S` for `f' ∈ S ∩ W`, `f ∈ S \ W` and `q ∈ {2, 3, 5}`.
4. So for most `f ∈ S` and each such `q`, `qf ∈ S` or `2qf ∈ S`. Then `4f, 6f, 10f ∈ S`, but `4f + 6f = 10f`.

Regularity is used only to enclose small sets in small closed subspaces.

## Other work

- `|S| < 𝔠` and Sidon `S`: AlphaProof (in Formal Conjectures). `S` with the Baire property: a comment of P. Chojecki on the problem's forum.
- [1337isnot1337/solved-conjectures, issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950): positive Banach density, and step 1 above (missing midpoints).
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents): the null case, and reductions including PR 151775, which also has step 1.

Step 1 was found here independently, the other steps are new to our knowledge (keyword searches on GitHub and the web, not exhaustive).

The proof and the Lean code were written by Claude (AI agents). License: Apache-2.0.
