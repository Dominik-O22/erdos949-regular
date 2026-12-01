# Singular continuum: proof outline

`V` is a vector space over ℚ, `κ = |V|` uncountable, `S ⊆ V` sum-free (no `a + b = c`, `a = b` included). *Good*: `A` with `A` and `A + A` off `S`.
For `z ∈ V`

$$E_z=\{b\in S:\ b+z\in S,\ b+z/2\notin S\}$$

is the set of midpoint defects in direction `z`. `M(Θ)` is the set of averages of `2^26` points of `Θ`, repetitions allowed.

## Theorem 1 (Lean: `good_of_low_rank`)

Suppose for every `c < κ` there are `Θ ⊆ V` with `|Θ| > c` and `ρ < κ` such that

$$|E_{p(y-x)}|\le\rho\qquad(x,y\in M(\Theta),\ p\in\mathbb N).$$

Then there is a good set of size `κ`.

Local form (Lean: `sharp`): if there is no good set of size `κ`, there are `c < κ` and a subspace `Γ`, `|Γ| < κ`, such that for every subspace `w ⊇ Γ`,
every `Θ ⊆ w` with `|Θ| > c` and every `e ∉ w`, some `p(e + v)` with `p ≥ 1`, `v ∈ w` lies in `E_{p(y-x)}` for some `x, y ∈ M(Θ)`.

*Outline.* Assume every good set has size `< κ`. The regular case is `Erdos949Regular`, so let `κ` be singular. The midpoints `b + z/2`, `b ∈ E_z`, form
a good set because

$$(b+z/2)+(b'+z/2)=b+(b'+z)\in S+S,$$

so `|E_z| < κ`. Write `V` as an increasing union of fewer than `κ` small subspaces `W_i`, and fix sets `Θ_i` of sizes tending to `κ` all of whose
directions have their defects inside `W_i`. Over `W_i`, "`p(e+θ+v) ∈ S`" passes from two points `θ` to their midpoint, for `e` outside `W_i`.

1. Good subsets of `B(r,l) = {a : a, 2a ∉ S, a + l ∈ S, r(a − l) ∈ S}`, dyadic `r ≤ 1`, have size at most some `c(r,l) < κ`.
2. There are blocks `e + Θ ⊆ S` of all sizes, and one `q ∈ {2,3,5}` with `q(e+Θ)` and `2q(e + mid Θ)` off `S`. Otherwise the multiples 1, 4, 6, 10 of
   `e+θ` lie in `S`, and 4 + 6 = 10.
3. Gluing these blocks fails, so one `x ∈ S` has `q(e+Θ+x) ⊆ S` for blocks of all sizes.
4. For any level function there is `u` of low level with `8(e+Θ+u) ⊆ S`.
5. Let `X_p = {w : p(e+Θ+w) ⊆ S}`. Then `0 ∈ X_1`, `x ∈ X_q`, `u ∈ X_8`. A midpoint rule and the bounds of step 1 give two points of `X_16` at distance
   `x/4`, or two points of `S` at distance `2x`. Either contradicts `x ∈ S`, through midpoint steps.

The level of a parameter is fixed after one earlier parameter, so the proof never uses two free parameters at once.

Corollary (Lean: `good_of_E_closed_chain`): the same conclusion holds if `V` is an increasing union of fewer than `κ` subspaces `W_i` of size `< κ` with
`E_z ⊆ W_i` for `z ∈ W_i`.

## Theorem 2 (Lean: `good_of_boundedPartition`, `erdos_949_of_boundedPartition`)

`BP(κ)`: for every function `r` from the finite subsets of `κ` to the cardinals below `κ`, and every `c < κ`, there is `H ⊆ κ` with `|H| > c` such that
`r` is bounded below `κ` on the subsets of `H` with at most `2^27` elements. If `cf κ > ω` and `BP(κ)`, every sum-free `S ⊆ V` has a good set of size `κ`.
(Apply Theorem 1 to basis vectors, with `r(F)` the supremum of `|E_z|` over the span of `F`.)

## Corollary 3 (paper, not in Lean)

Let `κ` be a singular strong limit cardinal of cofinality `μ > ω` and `P` a `μ`-c.c. forcing with `𝔠 = κ` in the extension. In the extension every
sum-free `S ⊆ ℝ` has `A` of size `𝔠` with `A` and `A + A` off `S`.

- *BP in the ground model.* Let `m = 2^27`, `ν ≥ c, μ` and `N = beth_{m-1}(ν)^+`, which is below `κ`. Colour the increasing `m`-tuples of `N` by the maximal
  level (an ordinal below `μ`) of their nonempty subsets. Erdős-Rado, `N → (ν^+)^m_ν`, gives a homogeneous set of size `ν^+`.
- *BP in the extension.* A level is decided by an antichain of fewer than `μ` conditions, and `μ` is regular. So every function into `μ` in the extension is
  bounded by one from the ground model. Cardinals from `μ` on survive.
- *Models.* Take GCH and `κ = ℵ_{ω₁}`. Adding `κ` Cohen or random reals is c.c.c. and gives `𝔠 = κ`. So `𝔠 = ℵ_{ω₁}` together with a positive answer to
  Erdős 949 is consistent, if ZFC is.

*Reading in ZFC.* Theorems 1 and 2 are proved in Lean's type theory. The proofs only use cardinals that are sizes of subsets of `V` or their successors, and
no universe as an object. We read them in ZFC by inspection, and this is what allows Theorem 2 to be used inside a forcing extension.

## What is not covered

Singular `𝔠` in general: `BP(𝔠)` can fail. Nothing here shows that Erdős 949 fails anywhere, and nothing here shows independence.
