import Erdos949Singular.Midpoints

open Cardinal Set

universe u

namespace Erdos949Singular

open Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {ι : Type u} [LinearOrder ι]

lemma exists_subset_card {X₀ : Type u} (X : Set X₀) (c : Cardinal.{u}) (h : c ≤ #X) : ∃ Y ⊆ X, #Y = c := le_mk_iff_exists_subset.1 h

section Main

variable (S : Set V) (hS : SumFree S) (hg : NoGood S) (W : ι → Submodule ℚ V) (hmono : Monotone W) (hcov : ∀ v, ∃ i, v ∈ W i)
  (hbig : ∀ c < #V, ∃ i, c < #(W i)) (hunc : ℵ₀ < #V) (hW : ∀ i, #(W i) < #V) (hι : #ι < #V)

include hbig hW hunc hι in
/-- A regular size above a given one, above `|W l|` and above `|ι|`. -/
lemma exists_size (c : Cardinal.{u}) (hc : c < #V) (l : ι) :
    ∃ lam < #V, lam.IsRegular ∧ c < lam ∧ #(W l) < lam ∧ #ι < lam := by
  set m : Cardinal.{u} := max (max c #(W l)) (max #ι ℵ₀) with hm
  have hmV : m < #V := max_lt (max_lt hc (hW l)) (max_lt hι hunc)
  obtain ⟨i, hi⟩ := hbig m hmV
  refine ⟨Order.succ m, (Order.succ_le_of_lt hi).trans_lt (hW i), isRegular_succ ((le_max_right _ _).trans (le_max_right _ _)), ?_, ?_, ?_⟩
  · exact Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
  · exact Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
  · exact Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))

include hS hg hmono hcov hbig hunc hW hι in
/-- For every `l` and dyadic `r ≤ 1` the good subsets of `B(r,l)` have bounded size. -/
lemma fine (n k : ℕ) (hk : k ≤ 2 ^ n) (l : V) :
    ∃ c < #V, ∀ A ⊆ Brl S ((k : ℚ) / 2 ^ n) l, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) → #A ≤ c := by
  classical
  by_contra hcon
  push Not at hcon
  -- the neighbours of `x`
  let F : V → ℕ × ℕ → Set V := fun x p =>
    (fun v => v - l - ((p.2 : ℚ) / 2 ^ p.1) • (x - l)) '' Ez S ((1 / 2 ^ p.1 : ℚ) • (x - l))
  let Nb : V → Set V := fun x => ⋃ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (2 ^ n + 1)), F x p
  have hNb : ∀ x, #(Nb x) < #V := by
    intro x
    have : ∀ s : Finset (ℕ × ℕ), #(⋃ p ∈ s, F x p : Set V) < #V := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using aleph0_pos.trans hunc
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert]
        exact (mk_union_le _ _).trans_lt (add_lt_of_lt hunc.le (mk_image_le.trans_lt (Ez_small S hS hg _)) ih)
    exact this _
  choose lv hlv using fun x => hbig _ (hNb x)
  refine glue_lvl S W hmono hcov hbig (Brl S ((k : ℚ) / 2 ^ n) l) lv (fun j => ?_) hg
  obtain ⟨lam, hlV, hreg, -, hl1, hl2⟩ := exists_size W hbig hunc hW hι 0 (pos_of_gt hunc) j
  obtain ⟨A, hAB, hAA, hAc⟩ := hcon lam hlV
  obtain ⟨D, hDA, hD⟩ := exists_subset_card A lam hAc.le
  obtain ⟨E, hED, hE, hEx⟩ := sub_small D {x | x ∈ W j ∧ lv x ≤ j} Nb (by rwa [hD])
    (by rw [hD]; exact (mk_le_mk_of_subset fun x hx => hx.1).trans_lt hl1)
    (fun x hx => by
      rw [hD]
      exact (mk_le_mk_of_subset inter_subset_right).trans_lt ((hlv x).trans_le (mk_le_mk_of_subset (hmono hx.2)) |>.trans hl1))
  have hEA := hED.trans hDA
  rw [hD] at hE
  refine ⟨E, hEA.trans hAB, by rwa [hE], by rwa [hE], by rwa [hE], fun a ha => (hAB (hEA ha)).1,
    fun a ha b hb => hAA a (hEA ha) b (hEA hb), ?_⟩
  intro a ha x hx hxW hxl hs
  have haB := hAB (hEA ha)
  apply hEx a ha x ⟨hxW, hxl⟩
  by_contra hN
  have h := exists_step_fin S (a + l) (x - l) haB.2.2.1 (by convert hs using 1; abel) n (by
    intro m hm k' hk' hE'
    refine hN (mem_biUnion (x := (m, k')) (by simp; omega) ⟨_, hE', ?_⟩)
    simp only; abel) k hk
  exact hS _ haB.2.2.1 _ hx.2.2.2 h

variable (N : ℕ) (hN : 26 ≤ N)
  (HL : ∀ c < #V, ∀ j, ∃ w ≥ W j, ∃ e, ∃ Θ₀ : Set V, c < #Θ₀ ∧ Flat S w N Θ₀ e)

include hg hmono hcov hbig hunc hW hι HL in
/-- Fat fibres: some shift of a flat set meets `S` in many points. -/
lemma fat (c : Cardinal.{u}) (hc : c < #V) (j : ι) :
    ∃ w ≥ W j, ∃ Θ₀ : Set V, ∃ e, Flat S w N Θ₀ e ∧ ∃ Θ ⊆ M Θ₀ 1, c < #Θ ∧ ∀ θ ∈ Θ, e + θ ∈ S := by
  classical
  by_contra hcon
  push Not at hcon
  have small : ∀ w ≥ W j, ∀ Θ₀ : Set V, ∀ e, Flat S w N Θ₀ e → #(M Θ₀ 1 ∩ {θ | e + θ ∈ S} : Set V) ≤ c := by
    intro w hi Θ₀ e hF
    by_contra h
    push Not at h
    obtain ⟨θ, hθ, hn⟩ := hcon w hi Θ₀ e hF _ inter_subset_left h
    exact hn hθ.2
  refine glue_lvl S W hmono hcov hbig univ (fun _ => j) (fun l => ?_) hg
  obtain ⟨lam, hlV, hreg, hcl, hl1, hl2⟩ := exists_size W hbig hunc hW hι c hc l
  obtain ⟨w, hi, e, Θ₁, hΘ₁, hF₁⟩ := HL lam hlV (max l j)
  obtain ⟨Θ₀, hs, hΘ₀⟩ := exists_subset_card Θ₁ lam hΘ₁.le
  have hF := hF₁.subset hs
  have hij : w ≥ W j := (hmono (le_max_right _ _)).trans hi
  have hil : W l ≤ w := (hmono (le_max_left _ _)).trans hi
  obtain ⟨Θ', hs', hΘ', hno⟩ := indep Θ₀ {m | (2 : ℚ) • e + (2 : ℚ) • m ∈ S} (by rw [hΘ₀]; exact hreg.aleph0_le) (by
    rw [hΘ₀]
    refine lt_of_le_of_lt ?_ hcl
    refine le_trans ?_ (small w hij _ _ hF.two)
    have hinj : Function.Injective (fun v : V => (2 : ℚ) • v) := smul_right_injective V two_ne_zero
    rw [← mk_image_eq (s := mids Θ₀ ∩ _) hinj]
    refine mk_le_mk_of_subset ?_
    rintro _ ⟨m, ⟨hm, hmS⟩, rfl⟩
    refine ⟨?_, hmS⟩
    rw [M_two]; exact ⟨m, hm, rfl⟩)
  rw [hΘ₀] at hΘ'
  obtain ⟨A, hA, hAc, hAx⟩ := sub_small Θ' (W l : Set V) (fun x => {θ | e + x + θ ∈ S}) (by rwa [hΘ']) (by rw [hΘ']; exact hl1) (by
    intro x hx
    rw [hΘ']
    refine lt_of_le_of_lt ?_ hcl
    refine le_trans (mk_le_mk_of_subset ?_) (small w hij Θ₀ (e + x) (hF.shift (hil hx)))
    exact inter_subset_inter_left _ (hs'.trans (subset_mids _)))
  rw [hΘ'] at hAc
  have hcard : #((fun θ => e + θ) '' A) = lam := by rw [mk_image_eq (add_right_injective e), hAc]
  refine ⟨(fun θ => e + θ) '' A, subset_univ _, by rwa [hcard], by rwa [hcard], by rwa [hcard], ?_, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    have := hAx θ hθ 0 (W l).zero_mem
    simpa using this
  · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩
    have := hno _ ⟨θ, hA hθ, θ', hA hθ', rfl⟩
    intro h; apply this
    simp only [mem_ofPred_eq]; convert h using 1; module
  · rintro _ ⟨θ, hθ, rfl⟩ x - hx -
    have := hAx θ hθ x hx
    intro h; apply this
    change e + x + θ ∈ S
    convert h using 1; simp only; abel

/-- A block for the scale `q`: `e + Θ ⊆ S`, and `q (e + Θ)` is good. -/
def QB (S : Set V) (N q : ℕ) (w : Submodule ℚ V) (e : V) (Θ₀ Θ : Set V) : Prop :=
  Flat S w N Θ₀ e ∧ Θ ⊆ M Θ₀ 6 ∧ (∀ θ ∈ Θ, e + θ ∈ S) ∧ (∀ θ ∈ Θ, (q : ℚ) • (e + θ) ∉ S) ∧
    ∀ m ∈ mids Θ, (2 * q : ℚ) • (e + m) ∉ S

lemma QB.subset {S : Set V} {N q : ℕ} {w : Submodule ℚ V} {e : V} {Θ₀ Θ Θ' : Set V} (h : QB S N q w e Θ₀ Θ)
    (hs : Θ' ⊆ Θ) : QB S N q w e Θ₀ Θ' :=
  ⟨h.1, hs.trans h.2.1, fun θ hθ => h.2.2.1 θ (hs hθ), fun θ hθ => h.2.2.2.1 θ (hs hθ),
    fun m hm => h.2.2.2.2 m (mids_mono hs hm)⟩

include hS hg hmono hcov hbig hunc hW hι HL hN in
/-- One of the scales `2, 3, 5` has blocks of all sizes at all levels. -/
lemma exists_q : ∃ q ∈ ({2, 3, 5} : Finset ℕ), ∀ c < #V, ∀ j, ∃ w ≥ W j, ∃ e Θ₀ Θ, QB S N q w e Θ₀ Θ ∧ c < #Θ := by
  classical
  have key : ∀ c < #V, ∀ j, ∃ q ∈ ({2, 3, 5} : Finset ℕ), ∃ w ≥ W j, ∃ e Θ₀ Θ, QB S N q w e Θ₀ Θ ∧ c < #Θ := by
    intro c hc j
    obtain ⟨w, hi, Θ₀, e, hF, Θ1, hΘ1, hc1, hS1⟩ := fat S hg W hmono hcov hbig hunc hW hι N HL (max c ℵ₀) (max_lt hc hunc) j
    obtain ⟨Θ, h1, h2, h3, h4⟩ := sat hF 5 (({3, 4, 5, 6, 10} : Finset ℕ).map ⟨fun n => (n, (0 : V)), fun a b h => (Prod.mk.inj h).1⟩)
      (by simp) (by
        intro t ht
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton] at ht
        obtain ⟨n, hn, rfl⟩ := ht
        exact ⟨by change n ≠ 0; omega, w.zero_mem⟩) 1 Θ1 (by omega) hΘ1 ((le_max_right _ _).trans hc1.le)
    have hone : ∀ θ ∈ Θ, (1 : ℚ) • (e + θ) ∈ S := by
      intro θ hθ
      have := h3 1 one_ne_zero 0 w.zero_mem (fun θ hθ => by
        change ((1 : ℕ) : ℚ) • (e + θ + 0) ∈ S; simpa using hS1 θ hθ) hθ
      change ((1 : ℕ) : ℚ) • (e + θ + 0) ∈ S at this
      simpa using this
    have hone' : ∀ m ∈ mids Θ, (1 : ℚ) • (e + m) ∈ S := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hh : ∀ θ ∈ Θ, θ ∈ Cnd S e 1 0 := fun θ hθ => by
        change ((1 : ℕ) : ℚ) • (e + θ + 0) ∈ S; simpa using hone θ hθ
      have := hF.mid one_ne_zero w.zero_mem (M_mono _ (by omega) (h1 hx)) (M_mono _ (by omega) (h1 hy)) (hh x hx) (hh y hy)
      change ((1 : ℕ) : ℚ) • (e + _ + 0) ∈ S at this
      simpa using this
    have dec : ∀ n ∈ ({3, 4, 5, 6, 10} : Finset ℕ), (∀ θ ∈ Θ, (n : ℚ) • (e + θ) ∈ S) ∨ ∀ m ∈ mids Θ, (n : ℚ) • (e + m) ∉ S := by
      intro n hn
      rcases h4 (n, 0) (Finset.mem_map.2 ⟨n, hn, rfl⟩) with h | h
      · left; intro θ hθ
        have : (n : ℚ) • (e + θ + 0) ∈ S := h hθ
        simpa using this
      · right; intro m hm hmS
        apply h m hm
        change (n : ℚ) • (e + m + 0) ∈ S
        simpa using hmS
    have hcΘ : c < #Θ := by rw [h2]; exact (le_max_left _ _).trans_lt hc1
    have add : ∀ a b : ℚ, ∀ x : V, a • x ∈ S → b • x ∈ S → (a + b) • x ∉ S := fun a b x ha hb => by
      rw [add_smul]; exact hS _ ha _ hb
    have mk : ∀ q ∈ ({2, 3, 5} : Finset ℕ), (∀ θ ∈ Θ, (q : ℚ) • (e + θ) ∉ S) → (∀ m ∈ mids Θ, (2 * q : ℚ) • (e + m) ∉ S) →
        ∃ q ∈ ({2, 3, 5} : Finset ℕ), ∃ w ≥ W j, ∃ e Θ₀ Θ, QB S N q w e Θ₀ Θ ∧ c < #Θ := by
      intro q hq a1 a2
      exact ⟨q, hq, w, hi, e, Θ₀, Θ, ⟨hF, h1, fun θ hθ => by simpa using hone θ hθ, a1, a2⟩, hcΘ⟩
    have d4 := dec 4 (by simp)
    have d3 := dec 3 (by simp)
    have d6 := dec 6 (by simp)
    have d5 := dec 5 (by simp)
    have d10 := dec 10 (by simp)
    push_cast at d4 d3 d6 d5 d10
    rcases d4 with d4 | d4
    swap
    · refine mk 2 (by simp) (fun θ hθ h => ?_) (fun m hm => ?_)
      · have := add 1 1 _ (hone θ hθ) (hone θ hθ); norm_num [-smul_add] at this h; exact this h
      · have := d4 m hm; norm_num [-smul_add] at this ⊢; exact this
    rcases d6 with d6 | d6
    swap
    · refine mk 3 (by simp) (fun θ hθ h => ?_) (fun m hm => ?_)
      · have := add 1 3 _ (hone θ hθ) (by exact_mod_cast h); norm_num [-smul_add] at this; exact this (d4 θ hθ)
      · have := d6 m hm; norm_num [-smul_add] at this ⊢; exact this
    rcases d10 with d10 | d10
    swap
    · refine mk 5 (by simp) (fun θ hθ h => ?_) (fun m hm => ?_)
      · have := add 1 4 _ (hone θ hθ) (d4 θ hθ); norm_num [-smul_add] at this; exact this (by exact_mod_cast h)
      · have := d10 m hm; norm_num [-smul_add] at this ⊢; exact this
    exfalso
    obtain ⟨θ₀, hθ₀⟩ : Θ.Nonempty := by
      rw [← mk_set_ne_zero_iff]; exact (zero_le.trans_lt hcΘ).ne'
    have := add 4 6 _ (d4 θ₀ hθ₀) (d6 θ₀ hθ₀)
    norm_num [-smul_add] at this
    exact this (d10 θ₀ hθ₀)
  by_contra hcon
  push Not at hcon
  obtain ⟨c2, hc2, j2, h2⟩ := hcon 2 (by simp)
  obtain ⟨c3, hc3, j3, h3⟩ := hcon 3 (by simp)
  obtain ⟨c5, hc5, j5, h5⟩ := hcon 5 (by simp)
  obtain ⟨q, hq, w, hi, e, Θ₀, Θ, hQ, hc⟩ := key (max c2 (max c3 c5)) (max_lt hc2 (max_lt hc3 hc5)) (max j2 (max j3 j5))
  have hi2 := (hmono (le_max_left j2 (max j3 j5))).trans hi
  have hi3 := (hmono ((le_max_left j3 j5).trans (le_max_right j2 _))).trans hi
  have hi5 := (hmono ((le_max_right j3 j5).trans (le_max_right j2 _))).trans hi
  simp only [max_lt_iff] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd (h2 w hi2 e Θ₀ Θ hQ) (not_le.2 hc.1)
  · exact absurd (h3 w hi3 e Θ₀ Θ hQ) (not_le.2 hc.2.1)
  · exact absurd (h5 w hi5 e Θ₀ Θ hQ) (not_le.2 hc.2.2)

include hg hmono hcov hbig hunc hW hι in
/-- One fixed conflicting point `x ∈ S` serves blocks of all sizes at all levels. -/
lemma exists_x (q : ℕ) (hq : q ≠ 0) (hQ : ∀ c < #V, ∀ j, ∃ w ≥ W j, ∃ e Θ₀ Θ, QB S N q w e Θ₀ Θ ∧ c < #Θ) :
    ∃ x ∈ S, ∀ c < #V, ∀ j, ∃ w ≥ W j, ∃ e Θ₀ Θ, QB S N q w e Θ₀ Θ ∧ c < #Θ ∧ ∀ θ ∈ Θ, (q : ℚ) • (e + θ + x) ∈ S := by
  classical
  by_contra hcon
  push Not at hcon
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  -- a level from which `x` causes no conflict
  have hlev : ∀ x ∈ S, ∃ k, ∀ w ≥ W k, ∀ e Θ₀ Θ, QB S N q w e Θ₀ Θ → #(Θ ∩ {θ | (q : ℚ) • (e + θ + x) ∈ S} : Set V) ≤ #(W k) := by
    intro x hx
    obtain ⟨c, hc, j, hj⟩ := hcon x hx
    obtain ⟨k, hk⟩ := hbig c hc
    refine ⟨max k j, fun w hi e Θ₀ Θ hQ => ?_⟩
    by_contra h
    push Not at h
    obtain ⟨θ, hθ, hn⟩ := hj w ((hmono (le_max_right _ _)).trans hi) e Θ₀ _ (hQ.subset inter_subset_left)
      ((hk.trans_le (mk_le_mk_of_subset (hmono (le_max_left _ _)))).trans h)
    exact hn hθ.2
  obtain ⟨i₀, -⟩ := hcov 0
  have : Nonempty ι := ⟨i₀⟩
  have : ∃ k : V → ι, ∀ x ∈ S, ∀ w ≥ W (k ((q : ℚ) • x)), ∀ e Θ₀ Θ, QB S N q w e Θ₀ Θ →
      #(Θ ∩ {θ | (q : ℚ) • (e + θ + x) ∈ S} : Set V) ≤ #(W (k ((q : ℚ) • x))) := by
    choose! k hk using hlev
    refine ⟨fun y => k ((q : ℚ)⁻¹ • y), fun x hx => ?_⟩
    have h1 : (q : ℚ)⁻¹ • ((q : ℚ) • x) = x := by rw [smul_smul, inv_mul_cancel₀ hq', one_smul]
    simp only [h1]
    exact hk x hx
  obtain ⟨k, hk⟩ := this
  refine glue_lvl S W hmono hcov hbig ((fun x : V => (q : ℚ) • x) '' S) k (fun l => ?_) hg
  obtain ⟨lam, hlV, hreg, -, hl1, hl2⟩ := exists_size W hbig hunc hW hι 0 (pos_of_gt hunc) l
  obtain ⟨w, hi, e, Θ₀, Θ1, hQ1, hc1⟩ := hQ lam hlV l
  obtain ⟨Θ, hs, hΘ⟩ := exists_subset_card Θ1 lam hc1.le
  have hQΘ := hQ1.subset hs
  obtain ⟨A, hA, hAc, hAx⟩ := sub_small Θ {x | x ∈ S ∧ (q : ℚ) • x ∈ W l ∧ k ((q : ℚ) • x) ≤ l} (fun x => {θ | (q : ℚ) • (e + θ + x) ∈ S})
    (by rwa [hΘ]) (by
      rw [hΘ]
      refine lt_of_le_of_lt ?_ hl1
      rw [← mk_image_eq (s := {x | x ∈ S ∧ (q : ℚ) • x ∈ W l ∧ k ((q : ℚ) • x) ≤ l}) (smul_right_injective V hq')]
      refine mk_le_mk_of_subset ?_
      rintro _ ⟨x, hx, rfl⟩; exact hx.2.1) (by
      intro x hx
      rw [hΘ]
      exact (hk x hx.1 w ((hmono hx.2.2).trans hi) e Θ₀ Θ hQΘ).trans_lt ((mk_le_mk_of_subset (hmono hx.2.2)).trans_lt hl1))
  rw [hΘ] at hAc
  have hcard : #((fun θ => (q : ℚ) • (e + θ)) '' A) = lam := by
    rw [mk_image_eq (fun a b hab => add_right_injective e (smul_right_injective V hq' hab)), hAc]
  obtain ⟨-, -, q4, q5, q6⟩ := hQΘ.subset hA
  refine ⟨(fun θ => (q : ℚ) • (e + θ)) '' A, ?_, by rwa [hcard], by rwa [hcard], by rwa [hcard], ?_, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact ⟨_, q4 θ hθ, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact q5 θ hθ
  · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩ h
    apply q6 _ ⟨θ, hθ, θ', hθ', rfl⟩
    convert h using 1; module
  · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨x, hx, rfl⟩ hxW hxl h
    apply hAx θ hθ x ⟨hx, hxW, hxl⟩
    simp only [mem_ofPred_eq]; convert h using 1; module

include hg hS hmono hcov hbig in
/-- The fibre point at scale `8` can be chosen of low level, for any level function. -/
lemma exists_u (k : V → ι) (s : V) (hs : s ∈ S) : ∃ j₀, ∀ j ≥ j₀, ∀ w ≥ W j, ∀ Θ₀ e, Flat S w N Θ₀ e → ∀ n, n + 1 ≤ N →
    ∀ Θ ⊆ M Θ₀ n, (#Θ).IsRegular → #(W j) < #Θ → #ι < #Θ → ∃ u ∈ w, k u ≤ j ∧ ∃ Θ' ⊆ M Θ₀ (n + 1), #Θ' = #Θ ∧
      (∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, Θ ⊆ Cnd S e p v → Θ' ⊆ Cnd S e p v) ∧ Θ' ⊆ Cnd S e 8 u := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨js, hjs⟩ := hcov s
  let g : V → V := fun y => (1 / 8 : ℚ) • y
  let g' : V → V := fun y => (1 / 8 : ℚ) • (y + (1 / 2 : ℚ) • s)
  refine glue_lvl S W hmono hcov hbig univ (fun y => max (k (g y)) (k (g' y))) (fun l => ?_) hg
  obtain ⟨j, hj, w, hi, Θ₀, e, hF, n, hn, Θ, hΘ, hreg, hc1, hc2, hno⟩ := hcon (max (max l js) (max (k 0) (k (g' 0))))
  have hlj : l ≤ j := (le_max_left _ _).trans ((le_max_left _ _).trans hj)
  have hsj : js ≤ j := (le_max_right _ _).trans ((le_max_left _ _).trans hj)
  have hkj : k 0 ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hkj' : k (g' 0) ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hsW : s ∈ w := hi (hmono hsj hjs)
  have hWl : #(W l) < #Θ := (mk_le_mk_of_subset (hmono hlj)).trans_lt hc1
  -- small traces
  have small : ∀ u ∈ w, k u ≤ j → ∀ Θ1 : Set V, Θ1 ⊆ M Θ₀ (n + 1) → #Θ1 = #Θ →
      (∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, Θ ⊆ Cnd S e p v → Θ1 ⊆ Cnd S e p v) → #(Θ1 ∩ Cnd S e 8 u : Set V) < #Θ := by
    intro u hu hku Θ1 h1 h2 h3
    by_contra h
    push Not at h
    refine hno u hu hku (Θ1 ∩ Cnd S e 8 u) (inter_subset_left.trans h1) (le_antisymm ?_ h)
      (fun p hp v hv hh => inter_subset_left.trans (h3 p hp v hv hh)) inter_subset_right
    exact (mk_le_mk_of_subset inter_subset_left).trans h2.le
  have inj8 : Function.Injective fun θ : V => (8 : ℚ) • (e + θ) :=
    fun a b hab => add_right_injective e (smul_right_injective V (by norm_num : (8 : ℚ) ≠ 0) hab)
  by_cases h16 : #(mids Θ ∩ Cnd S e 16 0 : Set V) < #Θ
  · obtain ⟨Θ1, h1, h2, h3⟩ := indep Θ _ hreg.aleph0_le h16
    have h1' : Θ1 ⊆ M Θ₀ (n + 1) := (h1.trans hΘ).trans (subset_mids _)
    obtain ⟨A, hA, hAc, hAx⟩ := sub_small Θ1 {y | y ∈ W l ∧ (k (g y) ≤ j)} (fun y => Cnd S e 8 (g y)) (by rwa [h2])
      (by rw [h2]; exact (mk_le_mk_of_subset fun y hy => hy.1).trans_lt hWl)
      (fun y hy => by
        rw [h2]
        exact small (g y) (w.smul_mem _ (hi (hmono hlj hy.1))) hy.2 Θ1 h1' h2 (fun p _ v _ hh => h1.trans hh))
    have hcard : #((fun θ => (8 : ℚ) • (e + θ)) '' A) = #Θ := by rw [mk_image_eq inj8, hAc, h2]
    refine ⟨(fun θ => (8 : ℚ) • (e + θ)) '' A, subset_univ _, by rwa [hcard], by rwa [hcard], by rwa [hcard], ?_, ?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩ h
      apply hAx θ hθ 0 ⟨(W l).zero_mem, by simpa [g] using hkj⟩
      change ((8 : ℕ) : ℚ) • (e + θ + g 0) ∈ S
      simpa [g] using h
    · rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩ h
      apply h3 _ ⟨θ, hA hθ, θ', hA hθ', rfl⟩
      change ((16 : ℕ) : ℚ) • (e + _ + 0) ∈ S
      convert h using 1; push_cast; module
    · rintro _ ⟨θ, hθ, rfl⟩ y - hyW hyk h
      apply hAx θ hθ y ⟨hyW, ((le_max_left _ _).trans hyk).trans hlj⟩
      change ((8 : ℕ) : ℚ) • (e + θ + (1 / 8 : ℚ) • y) ∈ S
      convert h using 1; push_cast; module
  · push Not at h16
    obtain ⟨Θ1, hs1, h2⟩ := exists_subset_card _ _ h16
    have h1' : Θ1 ⊆ M Θ₀ (n + 1) := (hs1.trans inter_subset_left).trans (mids_mono hΘ)
    have inh : ∀ p : ℕ, p ≠ 0 → ∀ v ∈ w, Θ ⊆ Cnd S e p v → Θ1 ⊆ Cnd S e p v := by
      intro p hp v hv hh m hm
      obtain ⟨⟨x, hx, y, hy, rfl⟩, -⟩ := hs1 hm
      exact hF.mid hp hv (M_mono _ (by omega) (hΘ hx)) (M_mono _ (by omega) (hΘ hy)) (hh hx) (hh hy)
    obtain ⟨A, hA, hAc, hAx⟩ := sub_small Θ1 {y | y ∈ W l ∧ (k (g' y) ≤ j)} (fun y => Cnd S e 8 (g' y)) (by rwa [h2])
      (by rw [h2]; exact (mk_le_mk_of_subset fun y hy => hy.1).trans_lt hWl)
      (fun y hy => by
        rw [h2]
        exact small (g' y) (w.smul_mem _ (w.add_mem (hi (hmono hlj hy.1)) (w.smul_mem _ hsW))) hy.2 Θ1 h1' h2 inh)
    have hcard : #((fun v => v + (1 / 2 : ℚ) • s) '' ((fun θ => (8 : ℚ) • (e + θ)) '' A)) = #Θ := by
      rw [mk_image_eq (add_left_injective _), mk_image_eq inj8, hAc, h2]
    refine ⟨(fun v => v + (1 / 2 : ℚ) • s) '' ((fun θ => (8 : ℚ) • (e + θ)) '' A), subset_univ _, by rwa [hcard], by rwa [hcard],
      by rwa [hcard], ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ h
      apply hAx θ hθ 0 ⟨(W l).zero_mem, hkj'⟩
      change ((8 : ℕ) : ℚ) • (e + θ + (1 / 8 : ℚ) • (0 + (1 / 2 : ℚ) • s)) ∈ S
      convert h using 1; push_cast; module
    · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ _ ⟨_, ⟨θ', hθ', rfl⟩, rfl⟩ h
      have hm := hF.mid (p := 16) (by norm_num) w.zero_mem (M_mono _ hn (h1' (hA hθ))) (M_mono _ hn (h1' (hA hθ')))
        (hs1 (hA hθ)).2 (hs1 (hA hθ')).2
      refine hS _ hm _ hs ?_
      convert h using 1; push_cast; module
    · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ y - hyW hyk h
      apply hAx θ hθ y ⟨hyW, ((le_max_right _ _).trans hyk).trans hlj⟩
      change ((8 : ℕ) : ℚ) • (e + θ + (1 / 8 : ℚ) • (y + (1 / 2 : ℚ) • s)) ∈ S
      convert h using 1; push_cast; module

end Main

end Erdos949Singular
