import Erdos949Singular.LocalForm

/-!
# Erdős 949 when the continuum is singular

`local_form` (file `LocalForm`) gives, for a sum-free `S` in a rational vector space `V` of uncountable size `κ`:

* `good_of_low_rank`: a set `A` of size `κ` with `A ∪ (A + A)` off `S` exists if sets `Θ` of all sizes `< κ` have midpoint defects
  bounded below `κ` in the directions built from averages of `2 ^ 26` of their points;
* `good_of_E_closed_chain`: it exists if `V` is an increasing union of fewer than `κ` small subspaces closed under midpoint defects;
* `good_of_boundedPartition`: it exists for every sum-free `S` if `cf κ > ω` and a partition property of `κ` holds;
* `erdos_949_of_low_rank`, `erdos_949_of_boundedPartition`: the corresponding statements about the reals.
-/

open Cardinal Set

universe u

namespace Erdos949Singular

open Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The conclusion of Erdős 949 in `V`. -/
def HasGood (S : Set V) : Prop := ∃ A : Set V, #A = #V ∧ (∀ a ∈ A, a ∉ S) ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S

lemma hasGood_of_not_noGood {S : Set V} (h : ¬ NoGood S) : HasGood S := by
  unfold NoGood at h
  push Not at h
  obtain ⟨A, h1, h2, h3⟩ := h
  exact ⟨A, le_antisymm (mk_set_le A) h3, h1, h2⟩

/-- **Low rank gives a good set.** -/
theorem good_of_low_rank (S : Set V) (hS : SumFree S) (hunc : ℵ₀ < #V)
    (h : ∀ c < #V, ∃ Θ : Set V, c < #Θ ∧ ∃ ρ < #V, ∀ x ∈ M Θ 26, ∀ y ∈ M Θ 26, ∀ p : ℕ, #(Ez S ((p : ℚ) • (y - x))) ≤ ρ) :
    HasGood S := by
  refine hasGood_of_not_noGood fun hg => ?_
  by_cases hreg : (#V).IsRegular
  · exact no_counterexample S hS hg hreg hunc
  obtain ⟨c, hc, Γ, hΓ, hlocal⟩ := local_form S hS hunc hg
  have hlim : ∀ c < #V, Order.succ c < #V := by
    intro c hc
    refine lt_of_le_of_ne (Order.succ_le_of_lt hc) fun heq => hreg ?_
    have hc0 : ℵ₀ ≤ c := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : Order.succ c ≤ ℵ₀ := Order.succ_le_of_lt hlt
      rw [heq] at h1
      exact absurd hunc (not_lt.2 h1)
    rw [← heq]; exact isRegular_succ hc0
  obtain ⟨Θ₁, hΘ₁, ρ, hρ, hr⟩ := h c hc
  obtain ⟨Θ, hΘs, hΘ⟩ := le_mk_iff_exists_subset.1 (Order.succ_le_of_lt hΘ₁)
  -- the subspace spanned by `Γ`, `Θ` and the defects in the directions of `Θ`
  let D : Set V := ⋃ q : (M Θ 26 ×ˢ M Θ 26 : Set (V × V)) × ℕ, Ez S ((q.2 : ℚ) • (q.1.1.2 - q.1.1.1))
  have hmono : M Θ 26 ⊆ M Θ₁ 26 := M_mono_left hΘs 26
  have hMΘ : #(M Θ 26) ≤ max (Order.succ c) ℵ₀ := by
    simpa [hΘ] using mk_M_le Θ 26
  have hmax : max (Order.succ c) ℵ₀ < #V := max_lt (hlim c hc) hunc
  have hD : #D < #V := by
    refine (mk_iUnion_le_sum_mk.trans (sum_le_mk_mul_iSup _)).trans_lt (mul_lt_of_lt hunc.le ?_ ?_)
    · rw [mk_prod, lift_uzero, mk_nat, lift_aleph0]
      refine mul_lt_of_lt hunc.le ?_ hunc
      rw [mk_setProd]
      exact mul_lt_of_lt hunc.le (hMΘ.trans_lt hmax) (hMΘ.trans_lt hmax)
    · refine (ciSup_le' fun q => ?_).trans_lt hρ
      exact hr _ (hmono q.1.2.1) _ (hmono q.1.2.2) q.2
  let X : Set V := (Γ : Set V) ∪ Θ ∪ D
  have hX : #X < #V := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hunc.le ((mk_union_le _ _).trans_lt (add_lt_of_lt hunc.le hΓ ?_)) hD)
    rw [hΘ]; exact hlim c hc
  let w := Submodule.span ℚ X
  have hw : #w < #V := (mk_span_le X).trans_lt (max_lt hX hunc)
  obtain ⟨e, he⟩ : ∃ e, e ∉ w := by
    by_contra hcon
    push Not at hcon
    have hwV : #w = #V := by
      rw [← mk_univ (α := V)]
      exact congrArg _ (congrArg Set.Elem (eq_univ_of_forall hcon : (w : Set V) = Set.univ))
    exact absurd hw (hwV ▸ lt_irrefl _)
  have hsub : X ⊆ (w : Set V) := Submodule.subset_span
  obtain ⟨p, hp, v, hv, x, hx, y, hy, hbad⟩ := hlocal w (fun g hg => hsub (Or.inl (Or.inl hg))) Θ
    (fun θ hθ => hsub (Or.inl (Or.inr hθ))) (by rw [hΘ]; exact Order.lt_succ c) e he
  have hmem : (p : ℚ) • (e + v) ∈ w := hsub (Or.inr (mem_iUnion.2 ⟨⟨⟨(x, y), hx, hy⟩, p⟩, hbad⟩))
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hev : e + v ∈ w := by
    have := w.smul_mem (p : ℚ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hp0, one_smul] at this
  exact he (by simpa using w.sub_mem hev hv)

/-- **E-closed chains.** If `V` is an increasing union of fewer than `#V` subspaces of size `< #V`, each containing the midpoint
defects in its own directions, there is a good set of full size. -/
theorem good_of_E_closed_chain {ι : Type u} [LinearOrder ι] (S : Set V) (hS : SumFree S) (W : ι → Submodule ℚ V)
    (hcov : ∀ v, ∃ i, v ∈ W i) (hunc : ℵ₀ < #V) (hW : ∀ i, #(W i) < #V) (hι : #ι < #V)
    (hE : ∀ i, ∀ z ∈ W i, Ez S z ⊆ W i) : HasGood S := by
  refine good_of_low_rank S hS hunc fun c hc => ?_
  obtain ⟨i, hi⟩ : ∃ i, c < #(W i) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Set.univ : Set V) = ⋃ i, (W i : Set V) := by ext v; simpa using hcov v
    have h2 : #V ≤ #ι * ⨆ i, #(W i : Set V) := by rw [← mk_univ, h1]; exact mk_iUnion_le _
    have h3 : (⨆ i, #(W i : Set V)) ≤ max c ℵ₀ := ciSup_le' fun i => (hcon i).trans (le_max_left _ _)
    have h4 : #ι * ⨆ i, #(W i : Set V) ≤ max #ι (max c ℵ₀) :=
      mul_le_of_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _) (h3.trans (le_max_right _ _))
    exact absurd (h2.trans h4) (not_le.2 (max_lt hι (max_lt hc hunc)))
  refine ⟨(W i : Set V), hi, #(W i), hW i, fun x hx y hy p => mk_le_mk_of_subset (hE i _ ?_)⟩
  have hM := M_sub (W i) (W i : Set V) Subset.rfl 26
  exact (W i).smul_mem _ ((W i).sub_mem (hM hy) (hM hx))

lemma M_span {I : Type u} (b : I → V) (H : Set I) (n : ℕ) : ∀ x ∈ M (b '' H) n, ∃ F : Finset I, (F : Set I) ⊆ H ∧ F.card ≤ 2 ^ n ∧
    x ∈ Submodule.span ℚ (b '' (F : Set I)) := by
  classical
  induction n with
  | zero =>
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨{i}, by simpa using hi, by simp, Submodule.subset_span ⟨i, by simp, rfl⟩⟩
  | succ n ih =>
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨F, hF, hFc, hxF⟩ := ih x hx
    obtain ⟨G, hG, hGc, hyG⟩ := ih y hy
    refine ⟨F ∪ G, by simp [hF, hG], (Finset.card_union_le _ _).trans (by rw [pow_succ]; omega), ?_⟩
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.span_mono (image_mono (by simp)) hxF
    · exact Submodule.span_mono (image_mono (by simp)) hyG

/-- Every function from the finite subsets of `I` to the cardinals below `#I` is bounded below `#I` on the subsets with at most
`2 ^ 27` elements of some `H`, with `H` larger than any prescribed cardinal below `#I`. True when `#I` is a singular strong limit of
uncountable cofinality, and preserved by `cf (#I)`-c.c. forcing. -/
def BoundedPartition (I : Type u) : Prop :=
  ∀ r : Finset I → Cardinal.{u}, (∀ F, r F < #I) → ∀ c < #I, ∃ H : Set I, c < #H ∧ ∃ ρ < #I,
    ∀ F : Finset I, (F : Set I) ⊆ H → F.card ≤ 2 ^ 27 → r F ≤ ρ

/-- **Partition form.** -/
theorem good_of_boundedPartition (S : Set V) (hS : SumFree S) (hcof : ℵ₀ < (#V).ord.cof) {I : Type u} (b : Module.Basis I ℚ V)
    (hI : #I = #V) (h : BoundedPartition I) : HasGood S := by
  classical
  refine hasGood_of_not_noGood fun hg => ?_
  have hunc : ℵ₀ < #V := hcof.trans_le (Ordinal.cof_ord_le _)
  obtain h' : ∀ r : Finset I → Cardinal.{u}, (∀ F, r F < #V) → ∀ c < #V, ∃ H : Set I, c < #H ∧ ∃ ρ < #V,
      ∀ F : Finset I, (F : Set I) ⊆ H → F.card ≤ 2 ^ 27 → r F ≤ ρ := by rw [← hI]; exact h
  obtain ⟨A, hA⟩ := good_of_low_rank S hS hunc (fun c hc => by
    obtain ⟨H, hH, ρ, hρ, hr⟩ := h' (fun F => ⨆ z : Submodule.span ℚ (b '' (F : Set I)), #(Ez S (z : V))) (fun F => by
      refine iSup_lt_of_lt_cof_ord (lt_of_le_of_lt ?_ hcof) fun z => Ez_small S hS hg _
      refine (mk_span_le _).trans (max_le ?_ le_rfl)
      exact (F.finite_toSet.image b).lt_aleph0.le) c hc
    refine ⟨b '' H, by rwa [mk_image_eq b.injective], ρ, hρ, fun x hx y hy p => ?_⟩
    obtain ⟨F, hF, hFc, hxF⟩ := M_span b H 26 x hx
    obtain ⟨G, hG, hGc, hyG⟩ := M_span b H 26 y hy
    refine le_trans ?_ (hr (F ∪ G) (by simp [hF, hG]) ((Finset.card_union_le _ _).trans (by norm_num at hFc hGc ⊢; omega)))
    have hz : (p : ℚ) • (y - x) ∈ Submodule.span ℚ (b '' ((F ∪ G : Finset I) : Set I)) :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.span_mono (image_mono (by simp)) hyG)
        (Submodule.span_mono (image_mono (by simp)) hxF))
    exact le_ciSup (f := fun z : Submodule.span ℚ (b '' ((F ∪ G : Finset I) : Set I)) => #(Ez S (z : V))) bddAbove_of_small ⟨_, hz⟩)
  exact absurd (hg A hA.2.1 hA.2.2) (by rw [hA.1]; exact lt_irrefl _)

open scoped Pointwise in
lemma real_of_hasGood {S : Set ℝ} (h : HasGood S) : ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  obtain ⟨A, hA, h1, h2⟩ := h
  refine ⟨A, fun a ha => h1 a ha, hA.trans mk_real, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h2 a ha b hb

open scoped Pointwise in
/-- Erdős 949 for `S`, whatever the continuum, under the low-rank hypothesis. -/
theorem erdos_949_of_low_rank (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h : ∀ c < 𝔠, ∃ Θ : Set ℝ, c < #Θ ∧ ∃ ρ < 𝔠, ∀ x ∈ M Θ 26, ∀ y ∈ M Θ 26, ∀ p : ℕ,
      #{b | b ∈ S ∧ b + (p : ℚ) • (y - x) ∈ S ∧ b + (1 / 2 : ℚ) • ((p : ℚ) • (y - x)) ∉ S} ≤ ρ) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  refine real_of_hasGood (good_of_low_rank S hS (by rw [mk_real]; exact aleph0_lt_continuum) ?_)
  rw [mk_real]; exact h

open scoped Pointwise in
/-- Erdős 949 for every `S` when the continuum has the bounded partition property. No regularity is assumed. -/
theorem erdos_949_of_boundedPartition (h : BoundedPartition ℝ) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) → ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  intro S hS
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hbI : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = #ℝ := by
    have := Real.rank_rat_real
    rw [← b.mk_eq_rank''] at this
    rw [this, mk_real]
  obtain ⟨e⟩ := Cardinal.eq.1 hbI
  have hcof : ℵ₀ < (#ℝ).ord.cof := by
    rw [mk_real, ← two_power_aleph0]
    exact lt_cof_ord_power le_rfl one_lt_two
  exact real_of_hasGood (good_of_boundedPartition S hS hcof (b.reindex e) rfl h)

end Erdos949Singular
