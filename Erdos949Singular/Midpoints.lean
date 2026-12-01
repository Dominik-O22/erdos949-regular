import Erdos949Regular

open Cardinal Set

universe u

namespace Erdos949Singular

open Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {ι : Type u} [LinearOrder ι]

/-- The set of midpoints of pairs from `Θ`. -/
def mids (Θ : Set V) : Set V := {m | ∃ x ∈ Θ, ∃ y ∈ Θ, m = (1 / 2 : ℚ) • (x + y)}

/-- `n`-fold midpoints: averages of `2 ^ n` points of `Θ`. -/
def M (Θ : Set V) : ℕ → Set V
  | 0 => Θ
  | n + 1 => mids (M Θ n)

lemma half_self (x : V) : (1 / 2 : ℚ) • (x + x) = x := by module

lemma subset_mids (Θ : Set V) : Θ ⊆ mids Θ := fun x hx => ⟨x, hx, x, hx, (half_self x).symm⟩

lemma mids_mono {Θ Θ' : Set V} (h : Θ ⊆ Θ') : mids Θ ⊆ mids Θ' := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact ⟨x, h hx, y, h hy, rfl⟩

lemma M_mono (Θ : Set V) : Monotone (M Θ) := monotone_nat_of_le_succ fun _ => subset_mids _

lemma M_mono_left {Θ Θ' : Set V} (h : Θ ⊆ Θ') (n : ℕ) : M Θ n ⊆ M Θ' n := by
  induction n with
  | zero => exact h
  | succ n ih => exact mids_mono ih

lemma M_two (Θ : Set V) (n : ℕ) : M ((fun v : V => (2 : ℚ) • v) '' Θ) n = (fun v : V => (2 : ℚ) • v) '' M Θ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    simp only [M, ih]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, by simp only; module⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by simp only; module⟩

lemma mids_sub (w : Submodule ℚ V) (Θ : Set V) (h : Θ ⊆ w) : mids Θ ⊆ w := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact w.smul_mem _ (w.add_mem (h hx) (h hy))

lemma M_sub (w : Submodule ℚ V) (Θ : Set V) (h : Θ ⊆ w) (n : ℕ) : M Θ n ⊆ w := by
  induction n with
  | zero => exact h
  | succ n ih => exact mids_sub w _ ih

/-- `Θ₀ ⊆ w`, `e ∉ w`, and the classes `p (e + w)` contain no midpoint defect in the direction `p (y - x)`. -/
def Flat (S : Set V) (w : Submodule ℚ V) (N : ℕ) (Θ₀ : Set V) (e : V) : Prop :=
  Θ₀ ⊆ w ∧ e ∉ w ∧ ∀ x ∈ M Θ₀ N, ∀ y ∈ M Θ₀ N, ∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, (p : ℚ) • (e + v) ∉ Ez S ((p : ℚ) • (y - x))

lemma Flat.subset {S : Set V} {w : Submodule ℚ V} {N : ℕ} {Θ Θ' : Set V} {e : V} (h : Flat S w N Θ e) (hs : Θ' ⊆ Θ) : Flat S w N Θ' e :=
  ⟨hs.trans h.1, h.2.1, fun x hx y hy p => h.2.2 x (M_mono_left hs N hx) y (M_mono_left hs N hy) p⟩

lemma Flat.shift {S : Set V} {w : Submodule ℚ V} {N : ℕ} {Θ : Set V} {e x : V} (h : Flat S w N Θ e) (hx : x ∈ w) : Flat S w N Θ (e + x) :=
  ⟨h.1, fun h' => h.2.1 (by simpa using w.sub_mem h' hx), fun a ha b hb p hp v hv => by
    rw [add_assoc]; exact h.2.2 a ha b hb p hp _ (w.add_mem hx hv)⟩

lemma Flat.two {S : Set V} {w : Submodule ℚ V} {N : ℕ} {Θ : Set V} {e : V} (h : Flat S w N Θ e) :
    Flat S w N ((fun v : V => (2 : ℚ) • v) '' Θ) ((2 : ℚ) • e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact w.smul_mem _ (h.1 hx)
  · intro h'
    have := w.smul_mem (1 / 2 : ℚ) h'
    rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at this
    exact h.2.1 this
  · intro x hx y hy p hp v hv
    rw [M_two] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have := h.2.2 x hx y hy (2 * p) (by omega) _ (w.smul_mem (1 / 2 : ℚ) hv)
    have h1 : ((2 * p : ℕ) : ℚ) • (e + (1 / 2 : ℚ) • v) = (p : ℚ) • ((2 : ℚ) • e + v) := by push_cast; module
    have h2 : ((2 * p : ℕ) : ℚ) • (y - x) = (p : ℚ) • ((2 : ℚ) • y - (2 : ℚ) • x) := by push_cast; module
    rwa [h1, h2] at this

/-- The shifts `θ` with `p (e + θ + v) ∈ S`. -/
def Cnd (S : Set V) (e : V) (p : ℕ) (v : V) : Set V := {θ | (p : ℚ) • (e + θ + v) ∈ S}

lemma Flat.mid {S : Set V} {w : Submodule ℚ V} {N : ℕ} {Θ₀ : Set V} {e : V} (h : Flat S w N Θ₀ e) {p : ℕ}
    (hp : p ≠ 0) {v : V} (hv : v ∈ w) {x y : V} (hx : x ∈ M Θ₀ N) (hy : y ∈ M Θ₀ N) (hxS : x ∈ Cnd S e p v)
    (hyS : y ∈ Cnd S e p v) : (1 / 2 : ℚ) • (x + y) ∈ Cnd S e p v := by
  by_contra hc
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hb : (p : ℚ) • (e + x + v) ∈ Ez S ((p : ℚ) • (y - x)) := by
    refine ⟨hxS, ?_, ?_⟩
    · have : (p : ℚ) • (e + y + v) ∈ S := hyS
      convert this using 1; module
    · intro h; apply hc; change (p : ℚ) • (e + (1 / 2 : ℚ) • (x + y) + v) ∈ S
      convert h using 1; module
  refine h.2.2 x hx y hy p hp (x + v) (w.add_mem (M_sub w _ h.1 _ hx) hv) ?_
  rwa [← add_assoc]

/-- If few midpoints lie in `X`, a subset of full size has no midpoint in `X`. -/
lemma indep (Θ X : Set V) (hinf : ℵ₀ ≤ #Θ) (hX : #(mids Θ ∩ X : Set V) < #Θ) :
    ∃ Θ' ⊆ Θ, #Θ' = #Θ ∧ ∀ m ∈ mids Θ', m ∉ X := by
  set Y : Set V := mids Θ ∩ X with hY
  obtain ⟨A, ⟨hAT, hA⟩, hmax⟩ := zorn_subset {A : Set V | A ⊆ Θ ∧ ∀ m ∈ mids A, m ∉ X} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun B hB => (hc hB).1, ?_⟩, fun B hB => subset_sUnion_of_mem hB⟩
    rintro m ⟨a, ⟨B, hB, ha⟩, b, ⟨B', hB', hb⟩, rfl⟩
    rcases hch.total hB hB' with h | h
    · exact (hc hB').2 _ ⟨a, h ha, b, hb, rfl⟩
    · exact (hc hB).2 _ ⟨a, ha, b, h hb, rfl⟩)
  refine ⟨A, hAT, ?_, hA⟩
  by_contra hne
  have hlt : #A < #Θ := lt_of_le_of_ne (mk_le_mk_of_subset hAT) hne
  have hcov : Θ ⊆ A ∪ (Y ∪ (fun q : V × V => (2 : ℚ) • q.1 - q.2) '' (Y ×ˢ A)) := by
    intro t ht
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    apply h1
    refine hmax (y := insert t A) ⟨insert_subset ht hAT, ?_⟩ (subset_insert _ _) (mem_insert _ _)
    rintro m ⟨x, hx, y, hy, rfl⟩ hmX
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rw [half_self] at hmX
      exact h2 ⟨subset_mids _ ht, hmX⟩
    · exact h3 ⟨((1 / 2 : ℚ) • (x + y), y), ⟨⟨⟨x, ht, y, hAT hy, rfl⟩, hmX⟩, hy⟩, by simp only; module⟩
    · exact h3 ⟨((1 / 2 : ℚ) • (x + y), x), ⟨⟨⟨x, hAT hx, y, ht, rfl⟩, hmX⟩, hx⟩, by simp only; module⟩
    · exact hA _ ⟨x, hx, y, hy, rfl⟩ hmX
  have h1 : #((fun q : V × V => (2 : ℚ) • q.1 - q.2) '' (Y ×ˢ A) : Set V) < #Θ := by
    refine mk_image_le.trans_lt ?_
    rw [mk_setProd]
    exact mul_lt_of_lt hinf hX hlt
  have h2 := (mk_le_mk_of_subset hcov).trans_lt ((mk_union_le _ _).trans_lt (add_lt_of_lt hinf hlt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hinf hX h1))))
  exact lt_irrefl _ h2

omit [Module ℚ V] in
/-- A set of regular size minus few small pieces keeps its size. -/
lemma sub_small (Θ Γ : Set V) (X : V → Set V) (hreg : (#Θ).IsRegular) (hΓ : #Γ < #Θ) (hX : ∀ y ∈ Γ, #(Θ ∩ X y : Set V) < #Θ) :
    ∃ A ⊆ Θ, #A = #Θ ∧ ∀ a ∈ A, ∀ y ∈ Γ, a ∉ X y := by
  refine ⟨Θ \ ⋃ y ∈ Γ, (Θ ∩ X y), sdiff_subset, ?_, ?_⟩
  · have h1 : #(⋃ y ∈ Γ, (Θ ∩ X y) : Set V) < #Θ := by
      rw [biUnion_eq_iUnion]
      refine (mk_iUnion_le_sum_mk).trans_lt ?_
      exact sum_lt_of_isRegular hreg hΓ fun i => hX i i.2
    refine le_antisymm (mk_le_mk_of_subset sdiff_subset) ?_
    by_contra hlt
    push Not at hlt
    have h2 : Θ ⊆ (Θ \ ⋃ y ∈ Γ, (Θ ∩ X y)) ∪ ⋃ y ∈ Γ, (Θ ∩ X y) := by intro x hx; by_cases h : x ∈ ⋃ y ∈ Γ, (Θ ∩ X y) <;> simp_all
    exact lt_irrefl _ ((mk_le_mk_of_subset h2).trans_lt ((mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le hlt h1)))
  · rintro a ⟨ha, hn⟩ y hy hx
    exact hn (mem_biUnion hy ⟨ha, hx⟩)

/-- Deciding finitely many conditions: each holds on all of `Θ'` or fails on all its midpoints. -/
lemma sat {S : Set V} {w : Submodule ℚ V} {N : ℕ} {Θ₀ : Set V} {e : V} (h : Flat S w N Θ₀ e) :
    ∀ (c : ℕ) (L : Finset (ℕ × V)), L.card = c → (∀ t ∈ L, t.1 ≠ 0 ∧ t.2 ∈ w) → ∀ (n : ℕ) (Θ : Set V), n + c ≤ N → Θ ⊆ M Θ₀ n →
      ℵ₀ ≤ #Θ → ∃ Θ' ⊆ M Θ₀ (n + c), #Θ' = #Θ ∧ (∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, Θ ⊆ Cnd S e p v → Θ' ⊆ Cnd S e p v) ∧
        ∀ t ∈ L, Θ' ⊆ Cnd S e t.1 t.2 ∨ ∀ m ∈ mids Θ', m ∉ Cnd S e t.1 t.2 := by
  classical
  intro c
  induction c with
  | zero =>
    intro L hL _ n Θ _ hΘ _
    rw [Finset.card_eq_zero] at hL
    subst hL
    exact ⟨Θ, hΘ, rfl, fun p _ v _ h => h, by simp⟩
  | succ c ih =>
    intro L hL hLw n Θ hn hΘ hinf
    by_cases hex : ∃ t ∈ L, #Θ ≤ #(mids Θ ∩ Cnd S e t.1 t.2 : Set V)
    · obtain ⟨t, htL, ht⟩ := hex
      obtain ⟨Θ1, hΘ1, hc1⟩ := le_mk_iff_exists_subset.1 ht
      obtain ⟨Θ', h1, h2, h3, h4⟩ := ih (L.erase t) (by rw [Finset.card_erase_of_mem htL, hL]; rfl)
        (fun s hs => hLw s (Finset.mem_of_mem_erase hs)) (n + 1) Θ1 (by omega)
        ((hΘ1.trans inter_subset_left).trans (mids_mono hΘ)) (by rwa [hc1])
      have inh : ∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, Θ ⊆ Cnd S e p v → Θ' ⊆ Cnd S e p v := by
        intro p hp v hv hΘp
        refine h3 p hp v hv fun m hm => ?_
        obtain ⟨⟨x, hx, y, hy, rfl⟩, -⟩ := hΘ1 hm
        exact h.mid hp hv (M_mono _ (by omega) (hΘ hx)) (M_mono _ (by omega) (hΘ hy)) (hΘp hx) (hΘp hy)
      refine ⟨Θ', by rwa [show n + (c + 1) = n + 1 + c by ring], h2.trans hc1, inh, fun s hs => ?_⟩
      by_cases hst : s = t
      · subst hst
        exact Or.inl (h3 _ (hLw _ htL).1 _ (hLw _ htL).2 (hΘ1.trans inter_subset_right))
      · exact h4 s (Finset.mem_erase.2 ⟨hst, hs⟩)
    · push Not at hex
      obtain ⟨Θ', h1, h2, h3⟩ := indep Θ (⋃ t ∈ L, Cnd S e t.1 t.2) hinf (by
        have : mids Θ ∩ (⋃ t ∈ L, Cnd S e t.1 t.2) = ⋃ t ∈ L, (mids Θ ∩ Cnd S e t.1 t.2) := by rw [inter_iUnion₂]
        rw [this]
        clear this hL hLw
        induction L using Finset.induction_on with
        | empty => simpa using aleph0_pos.trans_le hinf
        | insert a s ha ihs =>
          rw [Finset.set_biUnion_insert]
          exact (mk_union_le _ _).trans_lt (add_lt_of_lt hinf (hex a (by simp)) (ihs fun t ht => hex t (by simp [ht]))))
      refine ⟨Θ', h1.trans (hΘ.trans (M_mono _ (by omega))), h2, fun p _ v _ h => h1.trans h, fun t ht => Or.inr fun m hm hmt => ?_⟩
      exact h3 m hm (mem_biUnion ht hmt)

/-- Gluing with levels: only lower points of level at most `l` matter at stage `l`. -/
lemma glue_lvl (S : Set V) (W : ι → Submodule ℚ V) (hmono : Monotone W) (hcov : ∀ v, ∃ i, v ∈ W i)
    (hbig : ∀ c < #V, ∃ i, c < #(W i)) (T : Set V) (k : V → ι)
    (hT : ∀ l, ∃ A ⊆ T, #(W l) < #A ∧ #ι < #A ∧ (#A).IsRegular ∧ (∀ a ∈ A, a ∉ S) ∧ (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) ∧
      ∀ a ∈ A, ∀ x ∈ T, x ∈ W l → k x ≤ l → a + x ∉ S) : ¬ NoGood S := by
  intro hg
  choose lev hlev using hcov
  have hT' : ∀ l, ∃ m : ι, ∃ A ⊆ T, A ⊆ W m ∧ (∀ a ∈ A, k a ≤ m) ∧ #(W l) ≤ #A ∧ (∀ a ∈ A, a ∉ W l) ∧ (∀ a ∈ A, a ∉ S) ∧
      (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) ∧ ∀ a ∈ A, ∀ x ∈ T, x ∈ W l → k x ≤ l → a + x ∉ S := by
    intro l
    obtain ⟨A, hAT, hAl, hAι, hreg, hAS, hAA, hAx⟩ := hT l
    obtain ⟨D, hDA, hD, hDl⟩ := sub_small A {0} (fun _ => W l) hreg (by simpa using hreg.nat_lt 1)
      (fun _ _ => (mk_le_mk_of_subset inter_subset_right).trans_lt hAl)
    obtain ⟨m, hm⟩ := infinite_pigeonhole_card (fun a : D => max (k a) (lev a)) #A hD.ge hreg.aleph0_le (by
      rw [hreg.cof_ord]; exact hAι)
    refine ⟨m, {a | ∃ h : a ∈ D, max (k a) (lev a) = m}, fun a ⟨h, _⟩ => hAT (hDA h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a ⟨h, rfl⟩; exact hmono (le_max_right _ _) (hlev a)
    · rintro a ⟨h, rfl⟩; exact le_max_left _ _
    · refine hAl.le.trans (hm.trans (mk_le_of_injective (f := fun x => ⟨(x : D), x.1.2, x.2⟩) fun x y hxy => ?_))
      simp only [Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    · rintro a ⟨h, -⟩; exact hDl a h 0 rfl
    · rintro a ⟨h, -⟩; exact hAS a (hDA h)
    · rintro a ⟨h, -⟩ b ⟨h', -⟩; exact hAA a (hDA h) b (hDA h')
    · rintro a ⟨h, -⟩; exact hAx a (hDA h)
  choose m A hAT hAk hAm hAc hAl hAS hAA hAx using hT'
  have hne : ∀ l, (A l).Nonempty := by
    intro l
    rw [← mk_set_ne_zero_iff]
    intro h
    have := hAc l
    rw [h] at this
    have h2 : #(W l) ≠ 0 := mk_ne_zero _
    exact h2 (le_antisymm this (by simp))
  have hkl : ∀ l n, m l ≤ n → l < n := by
    intro l n h
    by_contra hlm
    obtain ⟨a, ha⟩ := hne l
    exact hAl l a ha (hmono (not_lt.1 hlm) (hmono h (hAk l ha)))
  obtain ⟨J, hJ, hmax⟩ := zorn_subset {J : Set ι | ∀ l ∈ J, ∀ l' ∈ J, l < l' → m l ≤ l'} (by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun B hB => subset_sUnion_of_mem hB⟩
    rintro l ⟨B, hB, hl⟩ l' ⟨B', hB', hl'⟩ hlt
    rcases hch.total hB hB' with h | h
    · exact hc hB' l (h hl) l' hl' hlt
    · exact hc hB l hl l' (h hl') hlt)
  have hunb : ∀ n, ∃ l ∈ J, n < m l := by
    intro n
    by_contra hcon
    push Not at hcon
    have hmJ : n ∈ J := by
      refine hmax (y := insert n J) ?_ (subset_insert _ _) (mem_insert _ _)
      rintro l (rfl | hl) l' (rfl | hl') hlt
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hlt.trans (hkl l' l (hcon l' hl'))) (lt_irrefl _)
      · exact hcon l hl
      · exact hJ l hl l' hl' hlt
    exact lt_irrefl n (hkl n n (hcon n hmJ))
  have hcof : ∀ n, ∃ l ∈ J, n ≤ l := by
    intro n
    obtain ⟨l₁, h₁, hm₁⟩ := hunb n
    by_cases h : n ≤ l₁
    · exact ⟨l₁, h₁, h⟩
    obtain ⟨l₂, h₂, hm₂⟩ := hunb (m l₁)
    rcases lt_trichotomy l₁ l₂ with hlt | heq | hlt
    · exact ⟨l₂, h₂, hm₁.le.trans (hJ l₁ h₁ l₂ h₂ hlt)⟩
    · subst heq; exact absurd hm₂ (lt_irrefl _)
    · have := hJ l₂ h₂ l₁ h₁ hlt
      exact absurd ((hkl l₁ _ le_rfl).trans hm₂) (not_lt.2 this)
  have hgood : #(⋃ l ∈ J, A l : Set V) < #V := by
    apply hg
    · intro a ha
      obtain ⟨l, -, hal⟩ := mem_iUnion₂.1 ha
      exact hAS l a hal
    · intro a ha b hb
      obtain ⟨l, hl, hal⟩ := mem_iUnion₂.1 ha
      obtain ⟨l', hl', hbl⟩ := mem_iUnion₂.1 hb
      rcases lt_trichotomy l l' with hlt | heq | hlt
      · rw [add_comm]
        have := hJ l hl l' hl' hlt
        exact hAx l' b hbl a (hAT l hal) (hmono this (hAk l hal)) ((hAm l a hal).trans this)
      · subst heq; exact hAA l a hal b hbl
      · have := hJ l' hl' l hl hlt
        exact hAx l a hal b (hAT l' hbl) (hmono this (hAk l' hbl)) ((hAm l' b hbl).trans this)
  obtain ⟨i, hi⟩ := hbig _ hgood
  obtain ⟨l, hl, hil⟩ := hcof i
  have h1 : #(W i) ≤ #(W l) := mk_le_mk_of_subset (hmono hil)
  have h2 : #(A l) ≤ #(⋃ l ∈ J, A l : Set V) := mk_le_mk_of_subset (subset_biUnion_of_mem (u := A) hl)
  exact absurd (hi.trans_le (h1.trans ((hAc l).trans h2))) (lt_irrefl _)

/-- Finite form of the midpoint-step lemma. -/
lemma exists_step_fin (S : Set V) (c z : V) (h0 : c ∈ S) (h1 : c + z ∈ S) :
    ∀ n : ℕ, (∀ m ≤ n, ∀ k : ℕ, k ≤ 2 ^ n → c + ((k : ℚ) / 2 ^ m) • z ∉ Ez S ((1 / 2 ^ m : ℚ) • z)) →
      ∀ k : ℕ, k ≤ 2 ^ n → c + ((k : ℚ) / 2 ^ n) • z ∈ S := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    interval_cases k
    · simpa using h0
    · simpa using h1
  | succ n ih =>
    intro h k hk
    have ih := ih fun m hm k hk => h m (by omega) k (hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have := ih m (by rw [pow_succ] at hk; omega)
      convert this using 3
      push_cast; rw [pow_succ]; field_simp
    · have a1 := ih m (by rw [pow_succ] at hk; omega)
      have a2 := ih (m + 1) (by rw [pow_succ] at hk; omega)
      by_contra hc
      refine h n (by omega) m (by rw [pow_succ] at hk ⊢; omega) ⟨a1, ?_, ?_⟩
      · convert a2 using 1
        rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
      · intro h3; apply hc; convert h3 using 1
        rw [add_assoc, smul_smul, ← add_smul]; congr 2; push_cast; rw [pow_succ]; field_simp

end Erdos949Singular
