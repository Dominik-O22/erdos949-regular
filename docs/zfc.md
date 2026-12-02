# Erdős 949: ZFC proofs of the regular case and of the singular-case criterion

Status (2 December 2026): written proof, not in Lean. An AI agent wrote it from the Lean in this repository (commit 28b5289; `sharp` is now
`local_form`), following it step by step. No human has read it yet. Every lemma names its Lean counterpart in a tag `[Lean: ...]`. No step failed, so there
is no GAP. Section 10 lists the places where the text differs from the Lean.

## 0. Why this note exists

Lean's type theory, with its hierarchy of universes, proves the consistency of ZFC. It is therefore strictly stronger than ZFC,
and a Lean proof on its own establishes a theorem of that stronger system. The forcing corollary (section 8) applies the
singular-case criterion inside a forcing extension. That extension is a model of ZFC and need not satisfy anything more.
The claim that ZFC cannot prove a negative answer has the same need: it uses the regular case inside a model of ZFC + CH.

This note proves both results in ZFC. Section 7 lists every set-theoretic fact the proofs use and where each cardinal comes
from, so a reader can check that nothing beyond ZFC appears.

## 1. Setting

V is a vector space over ℚ, and κ = |V| is uncountable. S ⊆ V is **sum-free**: a + b ∉ S for all a, b ∈ S, a = b included.
In particular 0 ∉ S. A set A ⊆ V is **good** if

$$A\cap S=\emptyset\qquad\text{and}\qquad a+b\notin S\ \ (a,b\in A,\ a=b\text{ allowed}).$$

**NoGood** means that every good set has size < κ. "Small" means of size < κ. Dyadic numbers are k/2ⁿ with k, n ∈ ℕ.
For z, l ∈ V, a ratio r ∈ ℚ, a subspace W, e ∈ V and q ∈ ℚ put [Lean: `Ez`, `Brl`, `Xq`]

```math
E_z=\lbrace b\in S:\ b+z\in S,\ b+\tfrac12z\notin S\rbrace,
```

$$B(r,l)=\lbrace a:\ a\notin S,\ 2a\notin S,\ a+l\in S,\ r(a-l)\in S\rbrace,$$

```math
X_q(e)=\lbrace y\in W:\ q(e+y)\in S\rbrace.
```

E_z is the set of **midpoint defects** in direction z. Note E_0 = ∅. W is **E-closed** if E_z ⊆ W for every z ∈ W.

## 2. Theorem 1: regular κ

**Theorem 1** [Lean: `Erdos949Regular.no_counterexample`]. If κ = |V| is regular and uncountable and S ⊆ V is sum-free,
then V has a good set of size κ.

For V = ℝ this is the positive answer to Erdős 949 when 𝔠 is regular [Lean: `erdos_949_of_isRegular`], in particular under
CH, since ℵ₁ is regular [Lean: `erdos_949_of_CH`].

*Proof.* Assume NoGood and derive a contradiction through Lemmas 2.1 to 2.13.

**Lemma 2.1** [Lean: `greedy`]. Let C ⊆ V with x ∉ S and 2x ∉ S for every x ∈ C. Suppose that every small X ⊆ V has some
x ∈ C \ X with x + y ∉ S for all y ∈ X ∩ C. Then NoGood fails.

*Proof.* The sets A ⊆ C with a + b ∉ S for all a, b ∈ A are closed under unions of chains. Zorn's lemma gives a maximal one, A.
A is good, so under NoGood it is small. Take x for X = A. Then A ∪ {x} is in the family (x + x ∉ S, x + a ∉ S) and x ∉ A,
contradicting maximality. ∎

**Lemma 2.2** [Lean: `card_span_lt`, `card_biUnion_lt`, `card_iUnion_nat_lt`, `exists_closed`].
(a) The span of a set X has size at most max(|X|, ℵ₀).
(b) Let κ be regular and uncountable, and let E(z) ⊆ V be small for every z ∈ V. Every small X lies in a small subspace W
with E(z) ⊆ W for all z ∈ W.

*Proof.* (a) The span is the image of the finitely supported maps X → ℚ. (b) Put Y₀ = X and

```math
Y_{n+1}=\operatorname{span}\Bigl(Y_n\cup\bigcup_{z\in Y_n}E(z)\Bigr).
```

Each Yₙ is small by induction: the union of fewer than κ small sets is small because κ is regular. W = ⋃ₙ Yₙ is small
because cf κ > ω, it is a subspace, and z ∈ Yₙ gives E(z) ⊆ Yₙ₊₁. ∎

This is the only place in the proof of Theorem 1 where regularity of κ is used. Lemmas 2.7 and 2.9 also take countable unions
of small sets, which needs only cf κ > ω.

**Lemma 2.3** [Lean: `Ez_small`]. Under NoGood every E_z is small. This needs no regularity.

*Proof.* The map b ↦ b + z/2 is injective, and its image on E_z is good. Its points are off S by the definition of E_z, and

$$(b+\tfrac12z)+(b'+\tfrac12z)=b+(b'+z)\in S+S,$$

which is not in S. ∎

**Lemma 2.4** [Lean: `Xq_mid`]. Let W be an E-closed subspace, e ∉ W and q ≠ 0. Then X_q(e) is closed under midpoints.

*Proof.* Let x, y ∈ X_q(e) and suppose q(e + (x+y)/2) ∉ S. Then b = q(e+x) lies in E_z for z = q(y − x) ∈ W, because

$$b\in S,\qquad b+z=q(e+y)\in S,\qquad b+\tfrac12z=q\bigl(e+\tfrac{x+y}2\bigr)\notin S.$$

So b ∈ W, and e = b/q − x ∈ W, a contradiction. ∎

**Lemma 2.5** [Lean: `dyadic_mem`, `diff_not_mem`]. Same hypotheses. For x, y ∈ X_q(e) and dyadic r ∈ [0, 1],

$$q\thinspace r\thinspace(x-y)\notin S.$$

*Proof.* The set D = {v : y + v ∈ X_q(e)} is midpoint-closed by 2.4 and contains 0 and x − y. By induction on n it contains
(k/2ⁿ)(x − y) for k ≤ 2ⁿ: an odd numerator 2m + 1 over 2ⁿ⁺¹ gives the midpoint of m/2ⁿ and (m+1)/2ⁿ. So both
q(e + y) and q(e + y + r(x − y)) lie in S. If q r (x − y) ∈ S, then

$$q(e+y)+q\thinspace r\thinspace(x-y)=q\bigl(e+y+r(x-y)\bigr)\in S$$

is a sum of two elements of S lying in S. ∎

**Lemma 2.6** [Lean: `Brl_small_le`, `not_subset_of_small`]. B(r, l) is small for dyadic r ∈ [0, 1] and every l.

*Proof.* Suppose not, and apply 2.1 to C = B(r, l). Given a small X, take by 2.2 and 2.3 a small E-closed subspace W ⊇ X ∪ {l}.
B(r, l) is not small, so some a ∈ B(r, l) is not in W, and then a ∉ X. Suppose y ∈ X ∩ B(r, l) with a + y ∈ S. Put
e = a + l, so e ∉ W. Then 0 ∈ X₁(e) because a + l ∈ S, and y − l ∈ X₁(e) because e + (y − l) = a + y ∈ S. Lemma 2.5 with
q = 1 gives r(y − l) ∉ S, which contradicts y ∈ B(r, l). ∎

**Lemma 2.7** [Lean: `exists_nice`]. There is a small Z such that for every small E-closed subspace W ⊇ Z, every J ∈ ℕ and
every e ∉ W, some u ∈ W has

$$2^J(e+u)\in S.$$

*Proof.* S ≠ ∅, since otherwise V itself is good. Fix s₀ ∈ S and J. We claim that some small Z_J works for this J. If not,
apply 2.1 to C = {x : x ∉ S, 2x ∉ S}. Given a small X, the failure of Z = X ∪ {s₀} gives a small E-closed W ⊇ X ∪ {s₀} and
e ∉ W with 2^J(e + W) ∩ S = ∅. Some u ∈ W has 2^{J+1}(e + u) ∉ S. Otherwise u = 0 and u = s₀/2^{J+1} give

```math
2^{J+1}e\in S,\qquad 2^{J+1}e+s_0\in S,
```

a sum of two elements of S lying in S. Put x = 2^J(e + u). Then x ∉ S and 2x ∉ S. Also x ∉ X, since x ∈ W would put e in W.
For y ∈ X,

$$x+y=2^J\bigl(e+u+2^{-J}y\bigr)\in 2^J(e+W),$$

so x + y ∉ S. This contradicts 2.1. Choose Z_J for every J (countable choice) and put Z = ⋃_J Z_J, which is small since
cf κ > ω. ∎

**Lemma 2.8** [Lean: `rule`]. Let W be a subspace, e ∉ W, q ≠ 0, and q' ∈ ℚ with B(q'/q, l) ⊆ W for every l ∈ W. If
y ∈ X_q(e) and z ∈ X_{q'}(e), then

```math
m=\tfrac12(y+z)\in X_q(e)\cup X_{2q}(e).
```

*Proof.* Otherwise a = q(e + m) has a ∉ S and 2a ∉ S. With l = (q/2)(y − z) ∈ W,

$$a+l=q(e+y)\in S,\qquad \tfrac{q'}{q}(a-l)=q'(e+z)\in S.$$

So a ∈ B(q'/q, l) ⊆ W, and e = a/q − m ∈ W, a contradiction. ∎

**Lemma 2.9** [Lean: `exists_nice_closed`]. Let R be a set of dyadic ratios such that B(r, l) is small for all r ∈ R and l ∈ V.
Every small X lies in a small subspace W that is E-closed, has B(r, l) ⊆ W for r ∈ R and l ∈ W, and has the property of 2.7.

*Proof.* Apply 2.2 to E'(z) = E_z ∪ ⋃_{r∈R} B(r, z), a countable union of small sets, hence small. Use X ∪ Z with Z from 2.7. ∎

**Lemma 2.10** [Lean: `mult_not_mem`, `pigeon`]. Let W be as in 2.9 with R the dyadics in [0, 1] (allowed by 2.6), e ∉ W and
z₁, z₂ ∈ X₁(e). Then r(z₁ − z₂) ∉ S for every dyadic r ≥ 0.

*Proof.* Write r = k/2ⁿ, choose J with 4k ≤ 2^J, and take u ∈ X_{2^J}(e) by 2.7. Lemma 2.8 with q = 2^J and q' = 1 gives

```math
\tfrac12(u+z)\in X_{2^J}(e)\cup X_{2^{J+1}}(e)\qquad(z\in X_1(e)).
```

Apply it to z₂, to m = (z₁ + z₂)/2 (in X₁(e) by 2.4), and to z₁. The three points are p, p + d, p + 2d with d = (z₁ − z₂)/4,
so two of them lie in the same X_{2^{J'}}, J' ∈ {J, J + 1}, and differ by d or 2d. Lemma 2.5 with q = 2^{J'} and the ratio
4k/2^{n+J'} or 2k/2^{n+J'} (both at most 1) gives

```math
2^{J'}\cdot\frac{4k}{2^{n+J'}}\cdot\frac{z_1-z_2}{4}=\frac{k}{2^n}(z_1-z_2)\notin S,
```

and the same with 2k and (z₁ − z₂)/2 in the other case. ∎

**Lemma 2.11** [Lean: `Brl_small`]. B(r, l) is small for every dyadic r ≥ 0.

*Proof.* As 2.6, with W from 2.9 (R = dyadics in [0, 1]) and with 2.10 in place of 2.5. ∎

**Lemma 2.12** [Lean: `cross`]. Let W be as in 2.9 with R all dyadic r ≥ 0 (allowed by 2.11). If f ∈ S \ W, f' ∈ S ∩ W and
q ∈ ℕ, then q(f + f') ∉ S.

*Proof.* Suppose q(f + f') ∈ S, so f' ∈ X_q(f). Also 0 ∈ X₁(f). Lemma 2.8 with (q, q') = (1, q) gives f'/2 ∈ X₁(f) ∪ X₂(f).
Take u ∈ X₄(f) by 2.7 with J = 2. Lemma 2.8 with q = 4 and q' ∈ {1, 2, q} gives

```math
\tfrac12u,\qquad \tfrac12\bigl(u+\tfrac12f'\bigr),\qquad \tfrac12(u+f')\ \in\ X_4(f)\cup X_8(f).
```

These are p, p + d, p + 2d with d = f'/4. Two of them lie in the same X_Q, Q ∈ {4, 8}, and differ by d or 2d. In each of the
four cases Lemma 2.5 (ratio 1, 1/2, 1/2 or 1/4) gives f' ∉ S, because

$$4\cdot1\cdot\tfrac{f'}4=4\cdot\tfrac12\cdot\tfrac{f'}2=8\cdot\tfrac12\cdot\tfrac{f'}4=8\cdot\tfrac14\cdot\tfrac{f'}2=f'.$$

This contradicts f' ∈ S. ∎

**Lemma 2.13** [Lean: `Tq_small`]. For q ≥ 1 the set T_q = {f ∈ S : qf ∉ S, 2qf ∉ S} is small.

*Proof.* Otherwise apply 2.1 to C = qT_q. Given a small X, take W from 2.9 with all dyadic ratios and some f ∈ T_q \ W.
Then x = qf ∉ X, since x ∈ W would put f in W. If y = qf' ∈ X ∩ C, then f' ∈ S ∩ W, and x + y = q(f + f') ∉ S by 2.12. ∎

*End of the proof of Theorem 1.* S is not small. Otherwise apply 2.1 to C = {x : x ∉ S, 2x ∉ S}: given a small X, let W be the
span of X ∪ S (small by 2.2a) and a ∉ W. Then a ∉ S, 2a ∉ S, a ∉ X, and a + y ∈ S with y ∈ X would put a in W.
So S \ (T₂ ∪ T₃ ∪ T₅) contains some f. For q ∈ {2, 3, 5}, qf ∈ S or 2qf ∈ S. Now 2f = f + f ∉ S, so 4f ∈ S. If 3f ∈ S, then
f + 3f = 4f ∉ S, so 3f ∉ S and 6f ∈ S. And 5f = f + 4f ∉ S, so 10f ∈ S. But

$$4f+6f=10f,$$

with all three in S. ∎

## 3. Tools for the singular case

From here on S ⊆ V is sum-free and κ = |V| is uncountable. Sections 4 and 5 also assume NoGood.

**Midpoints** [Lean: `mids`, `M`, `M_mono`, `M_mono_left`, `M_two`, `M_sub`, `mk_M_le`]. mids(Θ) = {(x+y)/2 : x, y ∈ Θ},
M₀(Θ) = Θ and M_{n+1}(Θ) = mids(M_n(Θ)). Then Θ ⊆ mids(Θ), M_n(Θ) grows with n and with Θ, M_n(2Θ) = 2M_n(Θ), M_n(Θ) ⊆ w
for every subspace w ⊇ Θ, and |M_n(Θ)| ≤ max(|Θ|, ℵ₀). M_n(Θ) is the set of averages of 2ⁿ points of Θ, repetitions allowed.

**Flatness** [Lean: `Flat`, `Cnd`]. For a subspace w, N ∈ ℕ, Θ₀ ⊆ w and e ∉ w, **Flat(w, N, Θ₀, e)** means

```math
p(e+v)\notin E_{p(y-x)}\qquad(x,y\in M_N(\Theta_0),\ p\ge1\text{ in }\mathbb N,\ v\in w).
```

Write Cnd(e, p, v) = {θ : p(e + θ + v) ∈ S}.

**Lemma 3.1** [Lean: `Flat.subset`, `Flat.shift`, `Flat.two`, `Flat.mid`]. Let Flat(w, N, Θ₀, e) hold.
(a) Flat(w, N, Θ', e) holds for Θ' ⊆ Θ₀.
(b) Flat(w, N, Θ₀, e + x) holds for x ∈ w.
(c) Flat(w, N, 2Θ₀, 2e) holds.
(d) If p ≥ 1, v ∈ w and x, y ∈ M_N(Θ₀) ∩ Cnd(e, p, v), then (x+y)/2 ∈ Cnd(e, p, v).

*Proof.* (a) is clear. (b) e + x ∉ w, and p(e + x + v) = p(e + (x + v)) with x + v ∈ w. (c) 2Θ₀ ⊆ w and 2e ∉ w. Points of
M_N(2Θ₀) are 2x, 2y with x, y ∈ M_N(Θ₀), and

$$p(2e+v)=2p\bigl(e+\tfrac12v\bigr),\qquad p(2y-2x)=2p(y-x),$$

so the condition is flatness with 2p and v/2. (d) Otherwise b = p(e + x + v) lies in E_{p(y−x)}, since

$$b\in S,\qquad b+p(y-x)=p(e+y+v)\in S,\qquad b+\tfrac12p(y-x)=p\bigl(e+\tfrac{x+y}2+v\bigr)\notin S.$$

But b = p(e + (x + v)) with x + v ∈ w, which flatness forbids. ∎

**Lemma 3.2** [Lean: `indep`]. Let Θ be infinite, X a set and |mids(Θ) ∩ X| < |Θ|. Some Θ' ⊆ Θ with |Θ'| = |Θ| has
mids(Θ') ∩ X = ∅.

*Proof.* By Zorn, take a maximal A ⊆ Θ with mids(A) ∩ X = ∅, and suppose |A| < |Θ|. Let Y = mids(Θ) ∩ X. For t ∈ Θ \ A, the set
A ∪ {t} fails, so t ∈ Y (from (t+t)/2 = t) or (t + a)/2 ∈ Y for some a ∈ A. Hence

$$\Theta\subseteq A\cup Y\cup\lbrace2m-a:\ m\in Y,\ a\in A\rbrace,$$

whose size is less than |Θ| by cardinal arithmetic, since |Θ| is infinite. ∎

**Lemma 3.3** [Lean: `sub_small`]. Let |Θ| be regular, |Γ| < |Θ|, and |Θ ∩ X(y)| < |Θ| for y ∈ Γ. Then
Θ \ ⋃_{y∈Γ} X(y) has size |Θ|. (Regularity of |Θ|.)

**Lemma 3.4** [Lean: `sat`]. Let Flat(w, N, Θ₀, e) hold. Let L be a set of c pairs (p, v) with p ≥ 1 and v ∈ w, let n + c ≤ N,
and let Θ ⊆ M_n(Θ₀) be infinite. There is Θ' ⊆ M_{n+c}(Θ₀) with |Θ'| = |Θ| such that
(i) (inheritance) for all p ≥ 1 and v ∈ w, Θ ⊆ Cnd(e, p, v) implies Θ' ⊆ Cnd(e, p, v);
(ii) (decision) for each (p, v) ∈ L, either Θ' ⊆ Cnd(e, p, v) or mids(Θ') ∩ Cnd(e, p, v) = ∅.

*Proof.* Induction on c. For c = 0 take Θ' = Θ. Let c ≥ 1. Suppose first that some t ∈ L has |mids(Θ) ∩ Cnd_t| ≥ |Θ|. Choose
Θ₁ ⊆ mids(Θ) ∩ Cnd_t with |Θ₁| = |Θ|; then Θ₁ ⊆ M_{n+1}(Θ₀). If Θ ⊆ Cnd(e, p, v), then mids(Θ) ⊆ Cnd(e, p, v) by 3.1(d), so Θ₁
inherits. Apply the induction hypothesis to L \ {t}, n + 1 and Θ₁. Otherwise the finite union ⋃_{t∈L} (mids(Θ) ∩ Cnd_t) has
size < |Θ|, and 3.2 gives Θ' ⊆ Θ of full size whose midpoints avoid every Cnd_t. Inheritance is trivial since Θ' ⊆ Θ. ∎

**Chains.** A *chain* is a linearly ordered set ι with |ι| < κ and subspaces W_i (i ∈ ι) with W_i ⊆ W_j for i ≤ j,
⋃_i W_i = V, every |W_i| < κ, and for every c < κ some i with |W_i| > c. A *level function* is any map V → ι.

**Lemma 3.5** [Lean: `glue_lvl`]. Let (W_i) be a chain, T ⊆ V and k : V → ι. Suppose that for each l ∈ ι there is A ⊆ T such
that |A| is regular, |A| > |W_l| and |A| > |ι|, A is good, and

```math
a+x\notin S\qquad(a\in A,\ x\in T\cap W_l,\ k(x)\le l).
```

Then NoGood fails.

*Proof.* Assume NoGood. Choose lev(v) with v ∈ W_{lev(v)}. Fix l and A. A \ W_l has size |A|. The map a ↦ max(k(a), lev(a))
sends it into ι, and |ι| < |A| = cf |A|, so some fibre A_l has size |A|. Call its value m_l. Then A_l ⊆ T ∩ W_{m_l}, k ≤ m_l on
A_l, A_l ∩ W_l = ∅, |A_l| > |W_l|, and A_l keeps the other properties of A. If m_l ≤ n then l < n, because n ≤ l would give
A_l ⊆ W_{m_l} ⊆ W_n ⊆ W_l, while A_l ≠ ∅ misses W_l.

By Zorn take a maximal J ⊆ ι with m_l ≤ l' whenever l < l' are in J.
(α) For each n some l ∈ J has m_l > n. Otherwise every l ∈ J has m_l ≤ n, hence l < n, so J ∪ {n} keeps the property. By
maximality n ∈ J, and then m_n ≤ n gives n < n.
(β) J is cofinal in ι. Given n, take l₁ ∈ J with m_{l₁} > n. If l₁ ≥ n we are done. Otherwise take l₂ ∈ J with
m_{l₂} > m_{l₁}. If l₁ < l₂, then l₂ ≥ m_{l₁} > n. The case l₂ = l₁ is impossible. If l₂ < l₁, then
m_{l₂} ≤ l₁ < m_{l₁} < m_{l₂}, which is impossible.

G = ⋃_{l∈J} A_l is good. Let a ∈ A_l and b ∈ A_{l'} with l < l' in J. Then a ∈ T ∩ W_{m_l} ⊆ W_{l'} and k(a) ≤ m_l ≤ l', so
a + b ∉ S by the property of A_{l'}. Pairs inside one A_l are covered by goodness of A_l. So G is small, some W_i has
|W_i| > |G|, and by (β) some l ∈ J has l ≥ i. Then |W_i| ≤ |W_l| < |A_l| ≤ |G|, a contradiction. ∎

**Lemma 3.6** [Lean: `exists_step_fin`]. Let c₀, c₀ + z ∈ S, and suppose c₀ + (k'/2^m) z ∉ E_{z/2^m} for all m ≤ n and
k' ≤ 2ⁿ. Then c₀ + (k/2ⁿ) z ∈ S for all k ≤ 2ⁿ.

*Proof.* Induction on n. For an odd numerator, b = c₀ + (m'/2^{n−1}) z and b + z/2^{n−1} lie in S by induction, and
b ∉ E_{z/2^{n−1}}, so b + z/2ⁿ ∈ S. ∎

## 4. Blocks

Standing assumptions in this section: NoGood and a chain (W_i)_{i∈ι}.

**Lemma 4.1** [Lean: `exists_size`]. For c < κ and l ∈ ι there is a regular λ < κ with λ > c, λ > |W_l| and λ > |ι|.

*Proof.* Let m = max(c, |W_l|, |ι|, ℵ₀) < κ and λ = m⁺, which is regular. Some |W_i| > m, so λ ≤ |W_i| < κ. ∎

**Lemma 4.2** [Lean: `fine`]. For dyadic r = k/2ⁿ ≤ 1 and l ∈ V there is c(r, l) < κ such that |A| ≤ c(r, l) for every
A ⊆ B(r, l) with a + b ∉ S (a, b ∈ A). Such A are good, since B(r, l) ∩ S = ∅. NoGood makes each one small. The lemma bounds
them uniformly, which matters when κ is singular.

*Proof.* Suppose not. For x ∈ V put

```math
\mathrm{Nb}(x)=\bigcup_{m\le n,\ k'\le 2^n}\Bigl(E_{(x-l)/2^m}-l-\tfrac{k'}{2^m}(x-l)\Bigr),
```

a finite union of small sets (2.3), and choose lv(x) with |W_{lv(x)}| > |Nb(x)|. Apply 3.5 with T = B(r, l) and k = lv.
Given j, take λ from 4.1, a set A as in the lemma with |A| > λ, and D ⊆ A with |D| = λ. Let Γ = {x ∈ W_j : lv(x) ≤ j}, of
size < λ. For x ∈ Γ, |Nb(x)| < |W_{lv(x)}| ≤ |W_j| < λ. Lemma 3.3 gives D' ⊆ D of size λ missing Nb(x) for every x ∈ Γ. Only
the last condition of 3.5 needs checking. Let a ∈ D' and x ∈ B(r, l) ∩ W_j with lv(x) ≤ j, and suppose a + x ∈ S. Put
c₀ = a + l ∈ S and z = x − l, so c₀ + z = a + x ∈ S. Since a ∉ Nb(x), the hypothesis of 3.6 holds, so c₀ + rz ∈ S, that is,

$$(a+l)+r(x-l)\in S.$$

This is a sum of a + l ∈ S and r(x − l) ∈ S (as x ∈ B(r, l)), a contradiction. ∎

**Hypothesis (HL_N)** [Lean: `HL`]. For every c < κ and j ∈ ι there are a subspace w ⊇ W_j, e and Θ₀ with |Θ₀| > c and
Flat(w, N, Θ₀, e). Fix N ≥ 26.

**Lemma 4.3** [Lean: `fat`]. Assume (HL_N). For every c < κ and j there are w ⊇ W_j, Θ₀ and e with Flat(w, N, Θ₀, e), and
Θ ⊆ M₁(Θ₀) with |Θ| > c and e + Θ ⊆ S.

*Proof.* Suppose it fails for c and j. Then every flat (w, N, Θ₀, e) with w ⊇ W_j satisfies

```math
|M_1(\Theta_0)\cap(S-e)|\le c.\qquad(*)
```

Apply 3.5 with T = V (k plays no role). Given l, take λ from 4.1 for c and l, and from (HL_N) for λ and max(l, j) a flat
(w, N, Θ₁, e) with w ⊇ W_l ∪ W_j and |Θ₁| > λ. Shrink to Θ₀ ⊆ Θ₁ of size λ (3.1a).
First, (2Θ₀, 2e) is flat in w by 3.1(c), and M₁(2Θ₀) = 2 mids(Θ₀). So by (∗), |{m ∈ mids(Θ₀) : 2e + 2m ∈ S}| ≤ c < λ, and 3.2
gives Θ' ⊆ Θ₀ of size λ with 2e + 2m ∉ S for all m ∈ mids(Θ').
Second, for x ∈ W_l, (Θ₀, e + x) is flat by 3.1(b), so (∗) and Θ' ⊆ Θ₀ ⊆ M₁(Θ₀) give |{θ ∈ Θ' : e + x + θ ∈ S}| ≤ c < λ.
Lemma 3.3 with Γ = W_l gives A ⊆ Θ' of size λ with e + x + θ ∉ S for all θ ∈ A and x ∈ W_l.
The set e + A has size λ, misses S (take x = 0), and (e+θ) + (e+θ') = 2e + 2·(θ+θ')/2 ∉ S. Finally (e + θ) + x ∉ S for
x ∈ W_l. So 3.5 applies, contradicting NoGood. ∎

**Blocks** [Lean: `QB`]. For q ∈ ℕ, **QB_q(w, e, Θ₀, Θ)** means: Flat(w, N, Θ₀, e), Θ ⊆ M₆(Θ₀), e + Θ ⊆ S, q(e + θ) ∉ S for
θ ∈ Θ, and 2q(e + m) ∉ S for m ∈ mids(Θ). It passes to subsets of Θ [Lean: `QB.subset`]. In a block, q(e + Θ) is good, since

$$q(e+\theta)+q(e+\theta')=2q\bigl(e+\tfrac{\theta+\theta'}2\bigr).$$

**Lemma 4.4** [Lean: `exists_q`]. Assume (HL_N). Some q ∈ {2, 3, 5} has, for every c < κ and j, a block QB_q(w, e, Θ₀, Θ) with
w ⊇ W_j and |Θ| > c.

*Proof.* First, for each c and j some q ∈ {2, 3, 5} has such a block. Take from 4.3 (with max(c, ℵ₀)) a flat (w, Θ₀, e) and
Θ₁ ⊆ M₁(Θ₀) with |Θ₁| > max(c, ℵ₀) and e + Θ₁ ⊆ S. Lemma 3.4 with n = 1 and L = {(t, 0) : t ∈ {3, 4, 5, 6, 10}} gives
Θ ⊆ M₆(Θ₀) of size |Θ₁| with e + Θ ⊆ S (inheritance). For t ∈ {4, 6, 10} it also gives either t(e + Θ) ⊆ S or t(e + m) ∉ S
for all m ∈ mids(Θ). Write g = e + θ ∈ S for θ ∈ Θ.
If 4(e + m) ∉ S for all midpoints, q = 2 works: 2g = g + g ∉ S. Otherwise 4g ∈ S for all θ. Then, if 6(e + m) ∉ S for all
midpoints, q = 3 works: 3g ∈ S would make g + 3g = 4g a sum in S. Otherwise 6g ∈ S. Then, if 10(e + m) ∉ S for all
midpoints, q = 5 works: 5g = g + 4g ∉ S. Otherwise 4g, 6g and 10g lie in S, and 4g + 6g = 10g.
Now suppose each q ∈ {2, 3, 5} fails at some (c_q, j_q). Apply the first part to max c_q and max j_q. The chain is increasing,
so the resulting block works for its own q at (c_q, j_q), a contradiction. ∎

**Lemma 4.5** [Lean: `exists_x`]. Let q ≥ 1 be as in 4.4. Some x ∈ S has, for every c < κ and j, a block QB_q(w, e, Θ₀, Θ)
with w ⊇ W_j, |Θ| > c and

$$q(e+\theta+x)\in S\qquad(\theta\in\Theta).$$

*Proof.* Suppose not. For each x ∈ S there are c_x and j_x where it fails. Choose k_x ≥ j_x with |W_{k_x}| > c_x. Then every
block with w ⊇ W_{k_x} has

```math
|\lbrace\theta\in\Theta:\ q(e+\theta+x)\in S\rbrace|\le|W_{k_x}|,
```

since a larger such set would itself be a block of size > c_x for which x works. Apply 3.5 with T = qS and the level
k(qx) = k_x. Given l, take λ from 4.1 and a block QB_q(w, e, Θ₀, Θ) with w ⊇ W_l and |Θ| = λ (4.4, then shrink). Let
Γ = {x ∈ S : qx ∈ W_l, k_x ≤ l}, of size ≤ |W_l| < λ, and X(x) = {θ : q(e + θ + x) ∈ S}. For x ∈ Γ we have w ⊇ W_{k_x}, so
|Θ ∩ X(x)| ≤ |W_{k_x}| ≤ |W_l| < λ. Lemma 3.3 gives A ⊆ Θ of size λ. The set q(e + A) ⊆ qS is good (block), and for
y = qx ∈ T ∩ W_l with k(y) ≤ l, q(e + θ) + qx = q(e + θ + x) ∉ S. Lemma 3.5 contradicts NoGood. ∎

**Lemma 4.6** [Lean: `exists_u`]. Let k : V → ι and s ∈ S. There is j₀ ∈ ι with the following property. Let j ≥ j₀,
w ⊇ W_j, Flat(w, N, Θ₀, e), n + 1 ≤ N, and Θ ⊆ M_n(Θ₀) with |Θ| regular, |Θ| > |W_j| and |Θ| > |ι|. Then some u ∈ w with
k(u) ≤ j and some Θ' ⊆ M_{n+1}(Θ₀) with |Θ'| = |Θ| satisfy inheritance from Θ (as in 3.4(i)) and Θ' ⊆ Cnd(e, 8, u).

The level function k is fixed before j₀ is chosen. That order is what lets section 5 work one parameter at a time.

*Proof.* Suppose not: for every j₀ some configuration with j ≥ j₀ fails. Fix j_s with s ∈ W_{j_s}. Apply 3.5 with T = V and
the level y ↦ max(k(y/8), k((y + s/2)/8)). Given l, take a failing configuration with j ≥ l, j_s, k(0), k(s/16). Then s ∈ w
and |W_l| < |Θ|. Failure means:

(∗) for u ∈ w with k(u) ≤ j and Θ₁ ⊆ M_{n+1}(Θ₀) of size |Θ| inheriting from Θ, |Θ₁ ∩ Cnd(e, 8, u)| < |Θ|,

since otherwise Θ₁ ∩ Cnd(e, 8, u) would be a valid Θ'.

*Case 1:* |mids(Θ) ∩ Cnd(e, 16, 0)| < |Θ|. Lemma 3.2 gives Θ₁ ⊆ Θ of size |Θ| with 16(e + m) ∉ S for m ∈ mids(Θ₁). It inherits
trivially and Θ₁ ⊆ M_{n+1}(Θ₀). Lemma 3.3 with Γ = {y ∈ W_l : k(y/8) ≤ j} and X(y) = Cnd(e, 8, y/8), small by (∗), gives
A ⊆ Θ₁ of size |Θ|. The set 8(e + A) works in 3.5. It misses S (take y = 0, using k(0) ≤ j). Its inner sums are
16(e + (θ+θ')/2) ∉ S. For y ∈ W_l of level ≤ l ≤ j, 8(e + θ) + y = 8(e + θ + y/8) ∉ S.

*Case 2:* otherwise take Θ₁ ⊆ mids(Θ) ∩ Cnd(e, 16, 0) of size |Θ|. Then Θ₁ ⊆ M_{n+1}(Θ₀) and it inherits by 3.1(d). Lemma 3.3
with Γ = {y ∈ W_l : k((y + s/2)/8) ≤ j} and X(y) = Cnd(e, 8, (y + s/2)/8) gives A. The set 8(e + A) + s/2 works. It misses S,
because 8(e + θ) + s/2 = 8(e + θ + s/16) and k(s/16) ≤ j. Its inner sums are

$$16\bigl(e+\tfrac{\theta+\theta'}2\bigr)+s,$$

where the first term is in S by 3.1(d), since θ, θ' ∈ Cnd(e, 16, 0) ∩ M_N(Θ₀). Adding s ∈ S gives a point off S. For y of
level ≤ l, 8(e + θ) + s/2 + y = 8(e + θ + (y + s/2)/8) ∉ S.

In both cases 3.5 contradicts NoGood. ∎

## 5. The flat theorem

**Theorem 5.1** [Lean: `not_noGood_of_flat`]. Let S be sum-free, (W_i) a chain, and (HL_N) hold with N ≥ 26. Then NoGood fails.

*Proof.* Assume NoGood.

*Step 1.* Take q ∈ {2, 3, 5} from 4.4 and x ∈ S from 4.5.

*Step 2 (levels).* Let c(r, l) be as in 4.2. For v ∈ V put

$$\mathrm{Dirs}(x,v)=\lbrace2x,\ 4x,\ 8x,\ 16x,\ 4(x-v),\ 2(x-v),\ 2(x-3v),\ -4v,\ -2v,\ 4x-6v\rbrace.$$

Choose k(v) ∈ ι such that |W_{k(v)}| exceeds the finitely many cardinals

```math
c\Bigl(\tfrac{p'}{2^n},\ 2^{n-1}(w_1-w_2)\Bigr)\quad\text{and}\quad|E_z|
```

for n ∈ {3, 4}, p' ∈ {1, q}, w₁ ∈ {v, v/2, (v + x)/2}, w₂ ∈ {0, x} and z ∈ Dirs(x, v). Since x and q are fixed, k depends on v
alone.

*Step 3.* Take j₀ from 4.6 for this k and s = x, and j ≥ j₀ with x ∈ W_j. Take λ from 4.1 for j, and from 4.5 a block
QB_q(w, e, Θ₀, Θ) with w ⊇ W_j, |Θ| = λ (after shrinking) and q(e + Θ + x) ⊆ S. Lemma 4.6 with n = 6 gives v ∈ w with
k(v) ≤ j and Θ₂ ⊆ M₇(Θ₀) of size λ that inherits from Θ and has 8(e + Θ₂ + v) ⊆ S.

*Step 4 (decisions).* Let 𝒲 = {v/2, (v+x)/2, v/4, (v+x)/4, (v+2x)/4, (v+3x)/4} ⊆ w and L = {8, 16, 32} × 𝒲, 18 pairs. Lemma
3.4 with n = 7 (7 + 18 = 25 ≤ N) gives Θ₃ ⊆ M₂₅(Θ₀) of size λ. Write In(p, y) for p(e + Θ₃ + y) ⊆ S. By inheritance In(1, 0),
In(q, x) and In(8, v) hold. For p ∈ {8, 16, 32} and y ∈ 𝒲:

```math
\text{(D)}\qquad \mathrm{In}(p,y)\quad\text{or}\quad p(e+m+y)\notin S\ \text{ for all } m\in\operatorname{mids}(\Theta_3).
```

Every cardinal listed in Step 2 is below |W_{k(v)}| ≤ |W_j| < λ.

*Step 5 (pick).* For every finite F ⊆ V some θ ∈ Θ₃ has p(e + θ + y) ∉ E_z for all p ∈ {8, 16, 32}, y ∈ F and
z ∈ Dirs(x, v). Each bad set {θ : p(e + θ + y) ∈ E_z} has size ≤ |E_z| < λ, and there are finitely many.

*Step 6 (no close pairs).* A point b with b, b + 2x ∈ S and b ∉ E_{2x} would give b + x ∈ S, a sum of b ∈ S and x ∈ S. Call
this (N2). In the same way, b, b + 4x ∈ S with b ∉ E_{4x}, E_{2x} is impossible (N4), and so is b, b + 8x ∈ S with
b ∉ E_{8x}, E_{4x}, E_{2x} (N8). Picking θ by Step 5 with F = {y} and b = p(e + θ + y):
- In(8, y) and In(8, y + x/2) never both hold: b + 4x ∈ S, use (N4);
- In(16, y) and In(16, y + x/2) never both hold: b + 8x ∈ S, use (N8);
- In(16, y) and In(16, y + x/4) never both hold: b + 4x ∈ S, use (N4);
- In(32, y) and In(32, y + x/2) never both hold: b + 16x ∈ S and b ∉ E_{16x} give b + 8x ∈ S, then (N8).

*Step 7 (rule).* Let n ∈ {3, 4}, P = 2ⁿ, p' ∈ {1, q}, w₁ ∈ {v, v/2, (v + x)/2}, w₂ ∈ {0, x}, with In(P, w₁) and In(p', w₂), and
y = (w₁ + w₂)/2 ∈ 𝒲. Then In(P, y) or In(2P, y).
Otherwise (D) at P and at 2P gives P(e + m + y) ∉ S and 2P(e + m + y) ∉ S for all m ∈ mids(Θ₃) ⊇ Θ₃. With
l = (P/2)(w₁ − w₂), each a = P(e + θ + y), θ ∈ Θ₃, has a ∉ S, 2a ∉ S and

```math
a+l=P(e+\theta+w_1)\in S,\qquad \tfrac{p'}{P}(a-l)=p'(e+\theta+w_2)\in S,
```

so a ∈ B(p'/P, l), where p'/P ≤ 5/8 is dyadic. For θ, θ' ∈ Θ₃,

$$P(e+\theta+y)+P(e+\theta'+y)=2P\bigl(e+\tfrac{\theta+\theta'}2+y\bigr)\notin S.$$

So P(e + Θ₃ + y) is a set of size λ of the kind that 4.2 bounds by c(p'/P, l) < λ, a contradiction.
Write R0 for the rule with w₂ = 0 (p' = 1) and R1 for w₂ = x (p' = q).

*Step 8 (cases).* R0 and R1 at n = 3, w₁ = v give

$$\mathrm{In}(8,\tfrac v2)\ \text{or}\ \mathrm{In}(16,\tfrac v2),\qquad \mathrm{In}(8,\tfrac{v+x}2)\ \text{or}\ \mathrm{In}(16,\tfrac{v+x}2).$$

(b) If In(16, v/2), then In(16, v/4) or In(16, (v+2x)/4). R0 and R1 at n = 4, w₁ = v/2 put each of v/4 and (v+2x)/4 into
In(16, ·) or In(32, ·), and both in In(32, ·) is excluded by Step 6 (difference x/2).
(b') If In(16, (v+x)/2), then In(16, (v+x)/4) or In(16, (v+3x)/4), in the same way.

In the chains below every arrow is a midpoint step: b, b + z ∈ S and b ∉ E_z give b + z/2 ∈ S. Each b is 8(e + θ + y) with y in
the set F named in the case, and each z is in Dirs(x, v), so Step 5 provides b ∉ E_z.

*Case A: In(8, v/2).* If In(8, (v+x)/2), Step 6 applies (difference x/2). Otherwise In(16, (v+x)/2), and R1 at n = 3,
w₁ = v/2 gives In(8 or 16, (v+2x)/4).
- In(16, (v+2x)/4): by (b'), In(16, (v+x)/4) or In(16, (v+3x)/4), each at distance x/4 from (v+2x)/4. Step 6 applies.
- In(8, (v+2x)/4): pick θ for F = {v, 3v/4, 5v/8} and put s₀ = 8(e + θ + v) ∈ S. Then

```math
s_0+(-4v)=8(e+\theta+\tfrac v2)\in S\ \Rightarrow\ 8(e+\theta+\tfrac34v)\in S,
```

$$8(e+\theta+\tfrac34v)+(-2v)=8(e+\theta+\tfrac v2)\in S\ \Rightarrow\ 8(e+\theta+\tfrac58v)\in S,$$

```math
s_0+(4x-6v)=8(e+\theta+\tfrac{v+2x}4)\in S\ \Rightarrow\ s_0+2x-3v=8(e+\theta+\tfrac58v)+2x\in S.
```

So b = 8(e + θ + 5v/8) contradicts (N2).

*Case B: In(16, v/2).* If In(16, (v+x)/2), Step 6 applies. Otherwise In(8, (v+x)/2), and R0 at n = 3, w₁ = (v+x)/2 gives
In(8 or 16, (v+x)/4).
- In(16, (v+x)/4): by (b), In(16, v/4) or In(16, (v+2x)/4), each at distance x/4. Step 6 applies.
- In(8, (v+x)/4): pick θ for F = {v, (3v+x)/4, (5v+x)/8} and put s₀ = 8(e + θ + v). Then

```math
s_0+4(x-v)=8(e+\theta+\tfrac{v+x}2)\in S\ \Rightarrow\ 8(e+\theta+\tfrac{3v+x}4)\in S,
```

$$8(e+\theta+\tfrac{3v+x}4)+2(x-v)=8(e+\theta+\tfrac{v+x}2)\in S\ \Rightarrow\ 8(e+\theta+\tfrac{5v+3x}8)\in S,$$

```math
s_0+2(x-3v)=8(e+\theta+\tfrac{v+x}4)\in S\ \Rightarrow\ 8(e+\theta+\tfrac{5v+x}8)\in S.
```

So b = 8(e + θ + (5v+x)/8) has b + 2x = 8(e + θ + (5v+3x)/8) ∈ S and contradicts (N2).

Every case is contradictory. ∎

The arity: 4.3 uses M₁, 4.4 adds 5 decisions (M₆), 4.6 adds one (M₇), and Step 4 adds 18 (M₂₅). Lemma 3.1(d) is applied only
to points of M_{≤25}(Θ₀) ⊆ M₂₆(Θ₀).

## 6. The singular-case criterion

**Lemma 6.1** [Lean: `Erdos949Singular.sharp`; being renamed in the repo]. Let κ > ℵ₀ and NoGood. There are c < κ and a
subspace Γ with |Γ| < κ such that for every subspace w ⊇ Γ, every Θ ⊆ w with |Θ| > c and every e ∉ w there are p ≥ 1,
v ∈ w and x, y ∈ M₂₆(Θ) with

```math
p(e+v)\in E_{p(y-x)}.
```

In other words, no Flat(w, 26, Θ, e) with w ⊇ Γ and |Θ| > c exists. The corollary in section 8 needs this lemma only because
the proof of 6.2 goes through it.

*Proof.* If κ is regular, Theorem 1 contradicts NoGood. Let κ be singular and μ = cf κ < κ. Well-order V in type κ and take a
cofinal C ⊆ κ of size μ, enumerated as (γ_i)_{i<μ} in any order. Let P_i be the set of v whose position is ≤ γ_i, so
|P_i| < κ, and put G_i = ⋃_{i'≤i} P_{i'} and W_i = span(G_i). Each G_i is a union of fewer than μ = cf κ sets of size < κ,
so |G_i| < κ and |W_i| < κ (2.2a). The W_i increase, cover V since C is cofinal, and |ι| = μ < κ. For c < κ some |G_i| > c,
since otherwise κ = |⋃ G_i| ≤ μ · c < κ. So (W_i)_{i<μ} is a chain. If the lemma failed, then for every c < κ and j, the
choice Γ = W_j would give a flat (w ⊇ W_j, 26, Θ, e) with |Θ| > c. That is (HL₂₆), and Theorem 5.1 contradicts NoGood. ∎

**Proposition 6.2** [Lean: `good_of_low_rank`]. Let κ > ℵ₀. Suppose that for every c < κ there are Θ ⊆ V with |Θ| > c and
ρ < κ such that

```math
|E_{p(y-x)}|\le\rho\qquad(x,y\in M_{26}(\Theta),\ p\in\mathbb N).
```

Then V has a good set of size κ.

*Proof.* Assume NoGood. If κ is regular, use Theorem 1. Otherwise κ is a limit cardinal, so c⁺ < κ for c < κ. Take c and Γ
from 6.1, and Θ₁, ρ from the hypothesis for c. Shrink to Θ ⊆ Θ₁ with |Θ| = c⁺, so |M₂₆(Θ)| ≤ max(c⁺, ℵ₀) < κ. Let D be the
union of the sets E_{p(y−x)} over x, y ∈ M₂₆(Θ) and p ∈ ℕ. Then

```math
|D|\le|M_{26}(\Theta)|^2\cdot\aleph_0\cdot\rho\lt\kappa.
```

Let w = span(Γ ∪ Θ ∪ D), small by 2.2(a), and e ∉ w. Lemma 6.1 gives p ≥ 1 and v ∈ w with p(e + v) ∈ D ⊆ w, so e ∈ w, a
contradiction. ∎

The same proof works when V is an increasing union of fewer than κ small E-closed subspaces [Lean: `good_of_E_closed_chain`].
The corollary does not need it.

**Bounded partition property.** Let I be a set with |I| = κ. **BP(I)** says: for every r from the finite subsets of I to the
cardinals below κ and every c < κ there are H ⊆ I with |H| > c and ρ < κ such that r(F) ≤ ρ for every F ⊆ H with
|F| ≤ 2²⁷ [Lean: `BoundedPartition`]. BP(I) depends only on |I|, so we also write BP(κ).

**Theorem 2** [Lean: `good_of_boundedPartition`; for V = ℝ, `erdos_949_of_boundedPartition`]. Let cf κ > ω, let V have a
basis (b_i)_{i∈I} with |I| = κ, and let BP(I) hold. Then every sum-free S ⊆ V has a good set of size κ.

For V = ℝ this reads: if BP(𝔠), every sum-free S ⊆ ℝ has A ⊆ ℝ \ S with |A| = 𝔠 and A + A ⊆ ℝ \ S. Here cf 𝔠 > ω is König's
theorem, and ℝ has a Hamel basis of size 𝔠.

*Proof.* Assume NoGood, so every E_z is small (2.3). Put

```math
r(F)=\sup\lbrace|E_z|:\ z\in\operatorname{span}(b_i:i\in F)\rbrace.
```

The span is countable and cf κ > ω, so r(F) < κ. Given c < κ, BP(I) gives H and ρ. Let Θ = {b_i : i ∈ H}, so |Θ| > c.
Every point of M₂₆(Θ) lies in the span of at most 2²⁶ of the b_i with i ∈ H [Lean: `M_span`]. So for x, y ∈ M₂₆(Θ) and p ∈ ℕ,
p(y − x) lies in the span of b_i, i ∈ F, for some F ⊆ H with |F| ≤ 2²⁷, and |E_{p(y−x)}| ≤ r(F) ≤ ρ. Proposition 6.2 gives a
good set of size κ, contradicting NoGood. ∎

## 7. What set theory the proofs use

Everything in sections 2 to 6 is an ordinary proof in ZFC. It uses:

- **Choice**, as Zorn's lemma (2.1, 3.2, 3.5), as choice functions (Z_J in 2.7; lev in 3.5; lv in 4.2; k_x in 4.5; c(r, l)
  and k in 5.1; the witnesses in 6.1 and 6.2), as a well-ordering of V (6.1), and as the existence of bases (Theorem 2 and
  its form for ℝ).
- **Cardinal arithmetic for infinite cardinals**: λ · λ = λ; |span X| ≤ max(|X|, ℵ₀); |M_n(Θ)| ≤ max(|Θ|, ℵ₀); a union of
  fewer than cf λ sets, each of size < λ, has size < λ.
- **Regularity**: successor cardinals are regular (4.1, 6.2); the pigeonhole principle for regular λ, used in 3.3 and 3.5:
  a set of size λ mapped into fewer than λ values has a fibre of size λ.
- **Regularity of κ itself** only in Theorem 1, and there only in Lemma 2.2(b), to enclose a small set in a small subspace
  closed under small-valued operations. Lemmas 2.7 and 2.9 need only cf κ > ω.
- **cf κ > ω** in Theorem 2, to keep r(F) below κ. For κ = 𝔠 this is König's theorem.

**Where each cardinal comes from.** κ = |V| is given. All other cardinals are sizes of subsets of V or of the index sets ℕ and
ι, or else they are one of the following, each below κ:

| cardinal | introduced in | why it is < κ |
|---|---|---|
| c, ρ | hypotheses of 6.2 and BP; output of 6.1 | given |
| μ = cf κ | 6.1, index set of the chain | κ singular |
| c⁺ | 6.2 | κ is a limit cardinal |
| λ = max(c, \|W_l\|, \|ι\|, ℵ₀)⁺ | 4.1, used in 4.2 to 4.6 and 5.1 | at most some \|W_i\| < κ |
| c(r, l) | 4.2 | proved |
| r(F), a countable supremum | Theorem 2 | cf κ > ω |

No cardinal above κ occurs. The sets formed are subsets of V, of V × V, of κ and of ι, functions between such sets, maps from
the finite subsets of I into κ, and families of subsets of V (in the Zorn arguments). No step quantifies over all sets. No step
uses a universe, a reflection principle or a large cardinal.

**So Theorems 1 and 2 hold in every model of ZFC, in particular in every forcing extension of a model of ZFC.**

How the Lean maps onto this: `Type u` is read as a set and `Cardinal.{u}` as the cardinals of such sets. `Ordinal.ToType` of an
ordinal is that ordinal. `Order.cof` is cofinality, `Module.Basis` a Hamel basis, and `zorn_subset` Zorn's lemma. The universe
parameter u only types the given sets. No statement or step quantifies over the types of a universe. The Lean proofs use the
axioms `propext`, `Classical.choice` and `Quot.sound`, all three true when types are read as sets.

## 8. The forcing corollary

**Corollary 3.** Let N be a model of ZFC (the ground model). Suppose that **in the ground model** κ is a singular strong limit
cardinal of cofinality μ > ω and P is a μ-c.c. forcing notion. Let G be P-generic over N, and suppose 𝔠 = κ in N[G]. Then in
N[G] every sum-free S ⊆ ℝ has A ⊆ ℝ \ S with |A| = 𝔠 and A + A ⊆ ℝ \ S.

*Proof.* Let m = 2²⁷.

*Step 1: BP(κ) holds in the ground model.* Work in N. Fix an increasing sequence of cardinals (κ_γ)_{γ<μ} cofinal in κ. Given
r and c < κ, let f(F) be the least γ with r(F) ≤ κ_γ. Let ν = max(c, μ) and ϑ = ℶ_{m−1}(ν)⁺. Then ϑ < κ, because κ is a strong
limit. Colour each m-element A ⊆ ϑ by

$$\chi(A)=\max\lbrace f(F):\ F\subseteq A\rbrace\lt\mu,$$

a finite maximum that includes F = ∅. There are at most ν colours. The Erdős-Rado theorem,

```math
\beth_{m-1}(\nu)^+\to(\nu^+)^m_\nu,
```

gives H ⊆ ϑ with |H| = ν⁺ > c on which χ is constant, equal to some γ. Every F ⊆ H with |F| ≤ m lies in an m-element subset of
H, so r(F) ≤ κ_γ. Take ρ = κ_γ.

*Step 2: BP(κ) holds in N[G].* Use two standard facts about μ-c.c. forcing for regular uncountable μ (Kunen, *Set Theory*,
ch. VII; Jech, *Set Theory*, ch. 14 and 15):
(F1) cardinals and cofinalities ≥ μ are preserved. So κ is a cardinal in N[G], and cf κ = μ there.
(F2) If X ∈ N and f : X → μ lies in N[G], some g : X → μ in N has f ≤ g pointwise. To see this, let p ∈ G force that ḟ maps
X into μ. For x ∈ X, conditions below p forcing different values of ḟ(x) are incompatible, so fewer than μ values are
possible. Let g(x) < μ bound them, using that μ is regular in N.
Now work in N[G]. Let r map the finite subsets of κ (the same sets as in N) to cardinals below κ, and let c < κ. The sequence
(κ_γ) is still cofinal in κ. Let f(F) be the least γ with r(F) ≤ κ_γ, and take g from (F2). In N, apply BP(κ) to
F ↦ κ_{g(F)} and c' = max(|c|^N, μ) < κ. This gives H ∈ N with |H|^N > c' and ρ < κ. By (F1), |H| is the same in N[G], since
|H|^N > μ. Also c ≤ |c|^N ≤ c' because c is a cardinal of N[G]. So |H| > c in N[G], and

```math
r(F)\le\kappa_{f(F)}\le\kappa_{g(F)}\le\rho\qquad(F\subseteq H,\ |F|\le m).
```

*Step 3: apply Theorem 2 in N[G].* N[G] is a model of ZFC, so Theorem 2 holds there (section 7). In N[G], |ℝ| = 𝔠 = κ, ℝ has a
Hamel basis indexed by a set of size κ, cf 𝔠 > ω by König, and BP(κ) holds by Step 2. Theorem 2 gives the good set. ∎

**Models.** Let N satisfy GCH and let κ = ℵ_{ω₁}. In N, κ is singular with cf κ = ω₁ > ω, and it is a strong limit, since
2^λ = λ⁺ < κ for λ < κ. Adding κ Cohen reals, or forcing with the measure algebra of {0,1}^κ (κ random reals), is c.c.c., hence
ω₁-c.c. It preserves all cardinals and gives 𝔠 = κ. The extension has at least κ distinct new reals. In the other direction, it
has at most (κ^ω)^N = κ reals by counting nice names, and κ^ω = κ in N because cf κ > ω and λ^ω ≤ λ⁺ < κ for λ < κ. Corollary 3
applies.

## 9. What this gives

1. **A negative answer is not provable in ZFC, if ZFC is consistent.** By Theorem 1 and the regularity of ℵ₁, ZFC proves
   "CH implies yes". ZFC + CH is consistent if ZFC is (Gödel's L). So ZFC does not prove "no".
2. **𝔠 = ℵ_{ω₁} together with a positive answer is consistent, if ZFC is.** Con(ZFC) gives Con(ZFC + GCH) (L), and the forcing
   of section 8 gives a model of ZFC + 𝔠 = ℵ_{ω₁} + "yes". The proof uses Theorem 2 only as a theorem of ZFC applied inside a
   model of ZFC. So the result is consistency relative to ZFC alone, with no inaccessible cardinals.
3. (The referee's remark, also ZFC.) For every regular uncountable λ ≤ 𝔠, every sum-free S ⊆ ℝ has a good set of size λ. Take
   a ℚ-subspace V' ⊆ ℝ of size λ and apply Theorem 1 to S ∩ V' in V'. Sums of elements of V' stay in V', so the good set for
   S ∩ V' is good for S.

## 10. Comparison with the Lean, and GAPs

**GAP: none.** Every Lean step has a direct ZFC reading. I followed every case split of the Lean and wrote out every algebraic
identity the Lean discharges with `module`. I did not re-run Lean.

Places where the text is shorter than the Lean, or says something the Lean leaves implicit:
- 4.4: the Lean also decides t = 3 and t = 5 and proves e + mids(Θ) ⊆ S (`hone'`). Neither is used.
- 3.5: the Lean records only |W_l| ≤ |A_l| and A_l ∩ W_l = ∅. That is all the proof needs.
- 6.1: the Lean's chain is indexed by the ordinal cf κ via `Ordinal.ToType`, with pieces from an arbitrary bijection onto a
  cofinal set. That is why G_i is a union over i' ≤ i.
- 6.2: the Lean hypothesis allows p = 0. E₀ = ∅, so this changes nothing.
- Section 8 is not in Lean. It is the argument of `docs/singular.md` (Corollary 3) and of the agent referee
  with two small repairs: the colouring's maximum includes F = ∅, and c is raised to at least μ in the ground model.
