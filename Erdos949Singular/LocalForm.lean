import Erdos949Singular.Flat

open Cardinal Set

universe u

namespace Erdos949Singular

open Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

lemma mk_span_le (X : Set V) : #(Submodule.span ℚ X) ≤ max (#X) ℵ₀ := by
  have hs : Function.Surjective (fun f : X →₀ ℚ => (⟨Finsupp.linearCombination ℚ (fun x : X => (x : V)) f, by
      exact (Finsupp.mem_span_iff_linearCombination ℚ X _).2 ⟨f, rfl⟩⟩ : Submodule.span ℚ X)) := by
    rintro ⟨y, hy⟩
    rw [Finsupp.mem_span_iff_linearCombination] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, Subtype.ext hf⟩
  refine (mk_le_of_surjective hs).trans ?_
  rcases isEmpty_or_nonempty X with he | hne
  · have : #(X →₀ ℚ) ≤ ℵ₀ := by
      have : Unique (X →₀ ℚ) := inferInstance
      rw [mk_eq_one]; exact one_le_aleph0
    exact this.trans (le_max_right _ _)
  · rw [mk_finsupp_lift_of_infinite']
    simp

lemma mk_M_le (Θ : Set V) (n : ℕ) : #(M Θ n) ≤ max #Θ ℵ₀ := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have : M Θ (n + 1) ⊆ (fun q : V × V => (1 / 2 : ℚ) • (q.1 + q.2)) '' (M Θ n ×ˢ M Θ n) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    refine (mk_le_mk_of_subset this).trans (mk_image_le.trans ?_)
    rw [mk_setProd]
    exact mul_le_of_le (le_max_right _ _) ih ih

/-- **Local form**, a necessary condition on a counterexample. If `S` has no good set of full size there are `c < |V|` and a small subspace `Γ` such that for every subspace
`w ⊇ Γ`, every `Θ ⊆ w` with more than `c` points and every `e ∉ w`, some class `p (e + w)`, `p ≥ 1`, contains a midpoint defect in a
direction `p (y - x)` with `x, y` averages of `2 ^ 26` points of `Θ`. -/
theorem local_form (S : Set V) (hS : SumFree S) (hunc : ℵ₀ < #V) (hg : NoGood S) :
    ∃ c < #V, ∃ Γ : Submodule ℚ V, #Γ < #V ∧ ∀ w ≥ Γ, ∀ Θ : Set V, Θ ⊆ w → c < #Θ → ∀ e ∉ w,
      ∃ p : ℕ, p ≠ 0 ∧ ∃ v ∈ w, ∃ x ∈ M Θ 26, ∃ y ∈ M Θ 26, (p : ℚ) • (e + v) ∈ Ez S ((p : ℚ) • (y - x)) := by
  classical
  by_contra hcon
  push Not at hcon
  by_cases hreg : (#V).IsRegular
  · exact no_counterexample S hS hg hreg hunc
  have hlim : ∀ c < #V, Order.succ c < #V := by
    intro c hc
    refine lt_of_le_of_ne (Order.succ_le_of_lt hc) fun heq => hreg ?_
    have : ℵ₀ ≤ c := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : Order.succ c ≤ ℵ₀ := Order.succ_le_of_lt hlt
      rw [heq] at h1
      exact absurd hunc (not_lt.2 h1)
    rw [← heq]; exact isRegular_succ this
  have hcof : (#V).ord.cof < #V := (IsSingular.of_not_isRegular hunc.le hreg).cof_ord_lt
  set μ : Cardinal.{u} := (#V).ord.cof with hμ
  have hμreg : μ.IsRegular := isRegular_cof (isSuccLimit_ord hunc.le)
  let ι : Type u := μ.ord.ToType
  have hι : #ι = μ := by simp [ι]
  have hsup : ∀ (s : Set ι) (f : ι → Set V), #s < μ → (∀ i ∈ s, #(f i) < #V) → #(⋃ i ∈ s, f i : Set V) < #V := by
    intro s f hs hf
    rw [biUnion_eq_iUnion]
    refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt hunc.le (hs.trans hcof) ?_)
    exact iSup_lt_of_lt_cof_ord hs fun i => hf i i.2
  have hIic : ∀ i : ι, #(Iic i) < μ := by
    intro i
    have h1 : #(Iio i) < μ := mk_Iio_toType_ord_lt i
    rw [← Iio_insert]
    exact (mk_insert_le).trans_lt (add_lt_of_lt hμreg.aleph0_le h1 (one_lt_aleph0.trans_le hμreg.aleph0_le))
  -- pieces covering `V`
  obtain ⟨P, hP, hPV⟩ : ∃ P : ι → Set V, (∀ i, #(P i) < #V) ∧ ∀ v, ∃ i, v ∈ P i := by
    obtain ⟨e⟩ : Nonempty (V ≃ (#V).ord.ToType) := Cardinal.eq.1 (by simp)
    obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq (α := (#V).ord.ToType)
    have hsc' : #s = μ := by rw [hsc]; simp [hμ]
    obtain ⟨f⟩ : Nonempty (ι ≃ s) := Cardinal.eq.1 (hι.trans hsc'.symm)
    refine ⟨fun i => {v | e v ≤ f i}, fun i => ?_, fun v => ?_⟩
    · have h1 : #(Iio (f i : (#V).ord.ToType)) < #V := mk_Iio_toType_ord_lt _
      have h2 : #(Iic (f i : (#V).ord.ToType)) < #V := by
        rw [← Iio_insert]
        exact (mk_insert_le).trans_lt (add_lt_of_lt hunc.le h1 (one_lt_aleph0.trans hunc))
      refine lt_of_le_of_lt (mk_le_of_injective (f := fun v : {v | e v ≤ f i} => (⟨e v, v.2⟩ : Iic (f i : (#V).ord.ToType))) ?_) h2
      intro a b hab
      exact Subtype.ext (e.injective (Subtype.mk.inj hab))
    · obtain ⟨t, ht, hvt⟩ := hs (e v)
      exact ⟨f.symm ⟨t, ht⟩, by simpa using hvt⟩
  let G : ι → Set V := fun i => ⋃ i' ∈ Iic i, P i'
  have hG : ∀ i, #(G i) < #V := fun i => hsup _ _ (hIic i) fun i' _ => hP i'
  let W : ι → Submodule ℚ V := fun i => Submodule.span ℚ (G i)
  have hGmono : Monotone G := fun i j hij => biUnion_subset_biUnion_left (Iic_subset_Iic.2 hij)
  have hmono : Monotone W := fun i j hij => Submodule.span_mono (hGmono hij)
  have hW : ∀ i, #(W i) < #V := fun i => (mk_span_le _).trans_lt (max_lt (hG i) hunc)
  have hcov : ∀ v, ∃ i, v ∈ W i := by
    intro v
    obtain ⟨i, hi⟩ := hPV v
    exact ⟨i, Submodule.subset_span (mem_biUnion (mem_Iic.2 le_rfl) hi)⟩
  have hιV : #ι < #V := by rw [hι]; exact hcof
  have hGbig : ∀ c < #V, ∃ i, c < #(G i) := by
    intro c hc
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Set V) = ⋃ i, G i := by
      ext v; simp only [mem_univ, mem_iUnion, true_iff]
      obtain ⟨i, hi⟩ := hPV v
      exact ⟨i, mem_biUnion (mem_Iic.2 le_rfl) hi⟩
    have h2 : #V ≤ #ι * ⨆ i, #(G i) := by
      rw [← mk_univ, h1]; exact mk_iUnion_le _
    exact absurd (h2.trans_lt (mul_lt_of_lt hunc.le hιV ((ciSup_le' hcon).trans_lt hc))) (lt_irrefl _)
  refine not_noGood_of_flat S hS W hmono hcov ?_ hunc hW hιV 26 le_rfl ?_ hg
  · intro c hc
    obtain ⟨i, hi⟩ := hGbig c hc
    exact ⟨i, hi.trans_le (mk_le_mk_of_subset Submodule.subset_span)⟩
  · intro c hc j
    obtain ⟨w, hw, Θ, hΘ, hcΘ, e, he, h⟩ := hcon c hc (W j) (hW j)
    exact ⟨w, hw, e, Θ, hcΘ, hΘ, he, fun x hx y hy p hp v hv => h p hp v hv x hx y hy⟩

end Erdos949Singular
