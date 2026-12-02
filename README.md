# Erdős 949: regular continuum, and some singular ones

[Erdős 949](https://www.erdosproblems.com/949): let `S ⊆ ℝ` be sum-free (no `a + b = c` in `S`, `a = b` included). Must there be
`A ⊆ ℝ \ S` of cardinality continuum with `A + A ⊆ ℝ \ S`?

- **Regular continuum (Lean):** yes, if the cardinality of the continuum is a regular cardinal, in particular under CH.
- **Any continuum (Lean):** yes for every `S` whose midpoint defects are bounded below `𝔠` in the directions of large sets. Yes for every `S` if `𝔠`
  has the partition property `BP`.
- **Some models with singular continuum (paper, from the second item):** yes in every extension with `𝔠 = κ` by a `μ`-c.c. forcing, over a ground model in which `κ` is a
  singular strong limit of cofinality `μ > ω`. In particular after adding `ℵ_{ω₁}` Cohen or random reals to a model of GCH. So `𝔠 = ℵ_{ω₁}` together
  with a positive answer is consistent, if ZFC is.

A negative answer cannot be proved in ZFC, if ZFC is consistent. **The general singular case is not settled here, so the problem itself stays open.**
Nothing here shows that it fails anywhere.

| Theorem | Statement |
|---|---|
| `Erdos949Regular.erdos_949_of_isRegular` | the statement of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean) under the hypothesis `𝔠.IsRegular` |
| `Erdos949Regular.erdos_949_of_CH` | the same under `𝔠 = ℵ₁` |
| `Erdos949Regular.no_counterexample` | the general form: any rational vector space of regular uncountable cardinality |
| `Erdos949Singular.good_of_low_rank` | any uncountable rational vector space, under the bound on midpoint defects |
| `Erdos949Singular.good_of_E_closed_chain` | the space is an increasing union of fewer than `κ` small subspaces closed under midpoint defects |
| `Erdos949Singular.good_of_boundedPartition` | every sum-free `S`, if `cf κ > ω` and `BP(κ)` |
| `Erdos949Singular.erdos_949_of_low_rank`, `erdos_949_of_boundedPartition` | the same for subsets of `ℝ`, with the conclusion of Formal Conjectures |
| `Erdos949Singular.local_form` | a necessary condition on a counterexample: one small subspace `Γ` and threshold `c` such that every subspace containing `Γ` has midpoint defects of a given form |

The singular part and the forcing argument are outlined in [docs/singular.md](docs/singular.md). [docs/zfc.md](docs/zfc.md) proves the regular case and
Theorem 2 in ZFC, so the forcing corollary and the claim about ZFC below do not rest on Lean's stronger type theory.

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The kernels gruszka and nano-lean accept exports of the main theorems of both parts.
No human has refereed the argument. AI agents refereed the singular part.

## Build

Lean 4.33.1 with Mathlib v4.33.1: `lake exe cache get && lake build`.

## Idea (regular case)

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

- `|S| < 𝔠` and Sidon `S`: AlphaProof (in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean)).
- `S` bounded above or below, and `S` not spanning `ℝ` over `ℚ`: [conjectures.io](https://github.com/conjectures-io/conjectures-contribution/blob/main/contributions/erdos-949/index.md) (Lean).
- Lebesgue measurable `S`: [erdosproblemaday, report 949](https://erdosproblemaday.com/report/949) (28 July 2026), in ZFC, with `A` perfect or an interval.
  In Lean on [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents): a Steinhaus lemma in reduction R1 for positive measure
  and the null case in R1.H1. Both are stated there for maximal `S`, but the arguments work for every sum-free `S`.
- `S` with the Baire property: a comment of P. Chojecki on the problem's forum. The erdosproblemaday report points out that the argument
  leaves out the sums `a + a`, and repairs it.
- [1337isnot1337/solved-conjectures, issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950) (27 November 2026): positive upper Banach
  density, and missing midpoints. [MIDPOINT-DEFECTS.md](https://github.com/1337isnot1337/solved-conjectures/blob/845801f2ec17595147800f678866d2db4658fd4f/research/erdos-949-sum-free-avoidance/MIDPOINT-DEFECTS.md)
  has step 1 for countable subspaces, for every continuum, and the start of step 2: dyadic multiples of a difference that occurs `𝔠` times avoid `S`.
- [PR 151775](https://github.com/lefttosolve2/open-math-agents/pull/151775) on open-math-agents (30 November 2026, open) also has the midpoint lemma of step 1. It also proves,
  at any continuum, the case that `|S ∩ (S − d)| ≤ κ < 𝔠` for all `d ≠ 0` outside a set of size `< 𝔠`. That is a special case of `erdos_949_of_low_rank`.
- Good sets of every regular uncountable size up to `𝔠`, with no assumption on `𝔠`: apply `no_counterexample` to subspaces of `ℝ`. Pointed out and checked in Lean
  by the [erdosproblemaday review](https://erdosproblemaday.com/submission/m5yv8g) of this repository (2 December 2026). So at a singular continuum only size `𝔠` itself is open.
- P. Koszmider, *Universal matrices and strongly unbounded functions*, Math. Res. Lett. 9 (2002): models with strongly unbounded functions on `ℵ_{ω₁}`, where `BP`
  fails. The argument of Corollary 3 (chain condition plus Erdős-Rado in the ground model) is standard.

None of the cases above needs an assumption on the continuum, except the last item. For a singular continuum they cover sets that the regular theorem does not.
We found step 1 independently. We have not seen the rest of step 2, steps 3 and 4, or any result on singular continuum in forcing extensions elsewhere (keyword searches on GitHub,
arXiv and the web, not exhaustive; MathSciNet and the problem's thread not checked).

The proof and the Lean code were written by Claude (AI agents). License: Apache-2.0.
