import Erdos949Singular.Blocks

open Cardinal Set

universe u

namespace Erdos949Singular

open Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {ι : Type u} [LinearOrder ι]

lemma step_mem {S : Set V} {b z : V} (h0 : b ∈ S) (h1 : b + z ∈ S) (hE : b ∉ Ez S z) : b + (1 / 2 : ℚ) • z ∈ S := by
  by_contra h; exact hE ⟨h0, h1, h⟩

/-- The directions at scales `8`, `16`, `32` used in the last step. -/
def Dirs (x v : V) : Set V := {(2 : ℚ) • x, (4 : ℚ) • x, (8 : ℚ) • x, (16 : ℚ) • x, (4 : ℚ) • (x - v), (2 : ℚ) • (x - v), (2 : ℚ) • (x - (3 : ℚ) • v),
  (-4 : ℚ) • v, (-2 : ℚ) • v, (4 : ℚ) • x - (6 : ℚ) • v}

set_option maxHeartbeats 1600000 in
/-- Main theorem in chain form: flat sets of all sizes along a chain give a good set. -/
theorem not_noGood_of_flat (S : Set V) (hS : SumFree S) (W : ι → Submodule ℚ V) (hmono : Monotone W) (hcov : ∀ v, ∃ i, v ∈ W i)
    (hbig : ∀ c < #V, ∃ i, c < #(W i)) (hunc : ℵ₀ < #V) (hW : ∀ i, #(W i) < #V) (hι : #ι < #V) (N : ℕ) (hN : 26 ≤ N)
    (HL : ∀ c < #V, ∀ j, ∃ w ≥ W j, ∃ e, ∃ Θ₀ : Set V, c < #Θ₀ ∧ Flat S w N Θ₀ e) : ¬ NoGood S := by
  classical
  intro hg
  obtain ⟨q, hq, hQ⟩ := exists_q S hS hg W hmono hcov hbig hunc hW hι N hN HL
  have hq5 : q = 2 ∨ q = 3 ∨ q = 5 := by simpa using hq
  have hq0 : q ≠ 0 := by omega
  obtain ⟨x, hxS, hx⟩ := exists_x S hg W hmono hcov hbig hunc hW hι N q hq0 hQ
  have hfine : ∀ (n k : ℕ) (l : V), ∃ c < #V, k ≤ 2 ^ n → ∀ A ⊆ Brl S ((k : ℚ) / 2 ^ n) l, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) → #A ≤ c := by
    intro n k l
    by_cases hk : k ≤ 2 ^ n
    · obtain ⟨c, hc, h⟩ := fine S hS hg W hmono hcov hbig hunc hW hι n k hk l
      exact ⟨c, hc, fun _ => h⟩
    · exact ⟨0, pos_of_gt hunc, fun h => absurd h hk⟩
  choose cf hcf hcfA using hfine
  have bound : ∀ F : Set Cardinal.{u}, F.Finite → (∀ c ∈ F, c < #V) → ∃ i, ∀ c ∈ F, c < #(W i) := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => intro _; obtain ⟨i, -⟩ := hcov 0; exact ⟨i, by simp⟩
    | insert _ _ ih =>
      intro h
      obtain ⟨i, hi⟩ := ih fun c hc => h c (mem_insert_of_mem _ hc)
      obtain ⟨i', hi'⟩ := hbig _ (h _ (mem_insert _ _))
      refine ⟨max i i', ?_⟩
      rintro c (rfl | hc)
      · exact hi'.trans_le (mk_le_mk_of_subset (hmono (le_max_right _ _)))
      · exact (hi c hc).trans_le (mk_le_mk_of_subset (hmono (le_max_left _ _)))
  have hlev : ∀ v : V, ∃ i, (∀ n ∈ ({3, 4} : Set ℕ), ∀ k ∈ ({1, q} : Set ℕ), ∀ w₁ ∈ ({v, (1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x)} : Set V),
      ∀ w₂ ∈ ({0, x} : Set V), cf n k ((2 ^ n / 2 : ℚ) • (w₁ - w₂)) < #(W i)) ∧ ∀ z ∈ Dirs x v, #(Ez S z) < #(W i) := by
    intro v
    have f1 : (({3, 4} : Set ℕ) ×ˢ (({1, q} : Set ℕ) ×ˢ ((({v, (1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x)} : Set V)) ×ˢ ({0, x} : Set V)))).Finite :=
      (Set.toFinite _).prod ((Set.toFinite _).prod ((Set.toFinite _).prod (Set.toFinite _)))
    have f2 : (Dirs x v).Finite := by unfold Dirs; exact Set.toFinite _
    obtain ⟨i, hi⟩ := bound _ ((f1.image fun t => cf t.1 t.2.1 ((2 ^ t.1 / 2 : ℚ) • (t.2.2.1 - t.2.2.2))).union (f2.image fun z => #(Ez S z))) (by
      rintro c (⟨t, -, rfl⟩ | ⟨z, -, rfl⟩)
      · exact hcf _ _ _
      · exact Ez_small S hS hg z)
    refine ⟨i, fun n hn k hk w₁ h₁ w₂ h₂ => hi _ (Or.inl ⟨(n, k, w₁, w₂), ⟨hn, hk, h₁, h₂⟩, rfl⟩), fun z hz => hi _ (Or.inr ⟨z, hz, rfl⟩)⟩
  choose k hk1 hk2 using hlev
  obtain ⟨j₀, hj₀⟩ := exists_u S hS hg W hmono hcov hbig N k x hxS
  obtain ⟨jx, hjx⟩ := hcov x
  set j := max j₀ jx with hj
  obtain ⟨lam, hlV, hreg, -, hl1, hl2⟩ := exists_size W hbig hunc hW hι 0 (pos_of_gt hunc) j
  obtain ⟨w₀, hi, e, Θ₀, Θ1, hQ1, hc1, hx1⟩ := hx lam hlV j
  obtain ⟨Θ, hs, hΘ⟩ := exists_subset_card Θ1 lam hc1.le
  obtain ⟨hF, hΘM, hΘS, -, -⟩ := hQ1.subset hs
  obtain ⟨v, hvW, hkv, Θ2, hΘ2, hc2, inh2, hv2⟩ := hj₀ j (le_max_left _ _) w₀ hi Θ₀ e hF 6 (by omega) Θ hΘM (by rwa [hΘ]) (by rwa [hΘ])
    (by rwa [hΘ])
  have hxW : x ∈ w₀ := hi (hmono (le_max_right _ _) hjx)
  -- decide the finitely many conditions
  let 𝒲 : Finset V := {(1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x), (1 / 4 : ℚ) • v, (1 / 4 : ℚ) • (v + x), (1 / 4 : ℚ) • (v + (2 : ℚ) • x),
    (1 / 4 : ℚ) • (v + (3 : ℚ) • x)}
  let L : Finset (ℕ × V) := ({8, 16, 32} : Finset ℕ) ×ˢ 𝒲
  have hLc : L.card ≤ 18 := by
    have h1 : 𝒲.card ≤ 6 := Finset.card_le_six
    have h2 : ({8, 16, 32} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    calc L.card = _ := Finset.card_product _ _
      _ ≤ 3 * 6 := Nat.mul_le_mul h2 h1
  have hWW : ∀ w ∈ 𝒲, w ∈ w₀ := by
    intro w hw
    simp only [𝒲, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact w₀.smul_mem _ hvW
      | exact w₀.smul_mem _ (w₀.add_mem hvW hxW)
      | exact w₀.smul_mem _ (w₀.add_mem hvW (w₀.smul_mem _ hxW))
  obtain ⟨Θ3, hΘ3, hc3, inh3, dec⟩ := sat hF L.card L rfl (by
    rintro ⟨p, w⟩ ht
    rw [Finset.mem_product] at ht
    refine ⟨?_, hWW _ ht.2⟩
    have := ht.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this; simp only; omega) 7 Θ2 (by omega) hΘ2 (by
      rw [hc2, hΘ]; exact hreg.aleph0_le)
  have hc3' : #Θ3 = lam := hc3.trans (hc2.trans hΘ)
  let In : ℕ → V → Prop := fun p w => ∀ θ ∈ Θ3, (p : ℚ) • (e + θ + w) ∈ S
  have dec' : ∀ p ∈ ({8, 16, 32} : Finset ℕ), ∀ w ∈ 𝒲, In p w ∨ ∀ m ∈ mids Θ3, (p : ℚ) • (e + m + w) ∉ S :=
    fun p hp w hw => dec (p, w) (Finset.mem_product.2 ⟨hp, hw⟩)
  have in0 : In 1 0 := inh3 1 one_ne_zero 0 w₀.zero_mem (inh2 1 one_ne_zero 0 w₀.zero_mem fun θ hθ => by
    change ((1 : ℕ) : ℚ) • (e + θ + 0) ∈ S; simpa using hΘS θ hθ)
  have inx : In q x := inh3 q hq0 x hxW (inh2 q hq0 x hxW fun θ hθ => hx1 θ (hs hθ))
  have inv : In 8 v := inh3 8 (by norm_num) v hvW hv2
  have hkj : #(W (k v)) ≤ #(W j) := mk_le_mk_of_subset (hmono hkv)
  -- a point avoiding the relevant defects
  have pick : ∀ B : Finset V, ∃ θ ∈ Θ3, ∀ w ∈ B, ∀ z ∈ Dirs x v, (8 : ℚ) • (e + θ + w) ∉ Ez S z ∧
      (16 : ℚ) • (e + θ + w) ∉ Ez S z ∧ (32 : ℚ) • (e + θ + w) ∉ Ez S z := by
    intro B
    have f2 : (Dirs x v).Finite := by unfold Dirs; exact Set.toFinite _
    let Bad : V × V → Set V := fun t => {θ | (8 : ℚ) • (e + θ + t.1) ∈ Ez S t.2} ∪ ({θ | (16 : ℚ) • (e + θ + t.1) ∈ Ez S t.2} ∪
      {θ | (32 : ℚ) • (e + θ + t.1) ∈ Ez S t.2})
    have inj : ∀ (c : ℚ) (w : V), c ≠ 0 → Function.Injective fun θ : V => c • (e + θ + w) := fun c w hc a b hab => by
      have h1 := smul_right_injective V hc hab
      exact add_right_injective e (add_left_injective w h1)
    have hBad : ∀ t ∈ (B : Set V) ×ˢ Dirs x v, #(Bad t) < lam := by
      rintro ⟨w, z⟩ ⟨-, hz⟩
      have hz' : #(Ez S z) < lam := (hk2 v z hz).trans_le hkj |>.trans hl1
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le ?_ ((mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le ?_ ?_)))
      · exact (mk_preimage_of_injective _ _ (inj 8 w (by norm_num))).trans_lt hz'
      · exact (mk_preimage_of_injective _ _ (inj 16 w (by norm_num))).trans_lt hz'
      · exact (mk_preimage_of_injective _ _ (inj 32 w (by norm_num))).trans_lt hz'
    have hUn : ∀ F : Set (V × V), F.Finite → F ⊆ (B : Set V) ×ˢ Dirs x v → #(⋃ t ∈ F, Bad t : Set V) < lam := by
      intro F hF
      induction F, hF using Set.Finite.induction_on with
      | empty => intro _; simpa using aleph0_pos.trans_le hreg.aleph0_le
      | insert _ _ ih =>
        intro h
        rw [biUnion_insert]
        exact (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le (hBad _ (h (mem_insert _ _))) (ih ((subset_insert _ _).trans h)))
    have h1 := hUn _ (B.finite_toSet.prod f2) Subset.rfl
    by_contra hcon
    push Not at hcon
    have h2 : Θ3 ⊆ ⋃ t ∈ (B : Set V) ×ˢ Dirs x v, Bad t := by
      intro θ hθ
      obtain ⟨w, hw, z, hz, h⟩ := hcon θ hθ
      refine mem_biUnion (x := (w, z)) ⟨hw, hz⟩ ?_
      by_cases h8 : (8 : ℚ) • (e + θ + w) ∈ Ez S z
      · exact Or.inl h8
      by_cases h16 : (16 : ℚ) • (e + θ + w) ∈ Ez S z
      · exact Or.inr (Or.inl h16)
      · exact Or.inr (Or.inr (h h8 h16))
    have h3 := mk_le_mk_of_subset h2
    rw [hc3'] at h3
    exact absurd h1 (not_lt.2 h3)
  -- no two points differing by `x / 2` or `x / 4`
  have D8 : ∀ b : V, b ∈ S → b + (8 : ℚ) • x ∈ S → b ∉ Ez S ((8 : ℚ) • x) → b ∉ Ez S ((4 : ℚ) • x) → b ∉ Ez S ((2 : ℚ) • x) → False := by
    intro b h0 h1 e1 e2 e3
    have s1 := step_mem h0 h1 e1
    have s2 := step_mem h0 (by convert s1 using 2; module) e2
    have s3 := step_mem h0 (by convert s2 using 2; module) e3
    refine hS b h0 x hxS ?_
    convert s3 using 2; module
  have D4 : ∀ b : V, b ∈ S → b + (4 : ℚ) • x ∈ S → b ∉ Ez S ((4 : ℚ) • x) → b ∉ Ez S ((2 : ℚ) • x) → False := by
    intro b h0 h1 e2 e3
    have s2 := step_mem h0 h1 e2
    have s3 := step_mem h0 (by convert s2 using 2; module) e3
    refine hS b h0 x hxS ?_
    convert s3 using 2; module
  have D2 : ∀ b : V, b ∈ S → b + (2 : ℚ) • x ∈ S → b ∉ Ez S ((2 : ℚ) • x) → False := by
    intro b h0 h1 e3
    have s3 := step_mem h0 h1 e3
    refine hS b h0 x hxS ?_
    convert s3 using 2; module
  have d2 : (2 : ℚ) • x ∈ Dirs x v := by simp [Dirs]
  have d4 : (4 : ℚ) • x ∈ Dirs x v := by simp [Dirs]
  have d8 : (8 : ℚ) • x ∈ Dirs x v := by simp [Dirs]
  have no8 : ∀ w w' : V, w' = w + (1 / 2 : ℚ) • x → In 8 w → In 8 w' → False := by
    rintro w _ rfl h1 h2
    obtain ⟨θ, hθ, hp⟩ := pick {w}
    have hp := fun z hz => hp w (by simp) z hz
    refine D4 ((8 : ℚ) • (e + θ + w)) (by exact_mod_cast h1 θ hθ) ?_ (hp _ d4).1 (hp _ d2).1
    have := h2 θ hθ
    convert this using 1; push_cast; module
  have no16 : ∀ w w' : V, w' = w + (1 / 2 : ℚ) • x → In 16 w → In 16 w' → False := by
    rintro w _ rfl h1 h2
    obtain ⟨θ, hθ, hp⟩ := pick {w}
    have hp := fun z hz => hp w (by simp) z hz
    refine D8 ((16 : ℚ) • (e + θ + w)) (by exact_mod_cast h1 θ hθ) ?_ (hp _ d8).2.1 (hp _ d4).2.1 (hp _ d2).2.1
    have := h2 θ hθ
    convert this using 1; push_cast; module
  have no16' : ∀ w w' : V, w' = w + (1 / 4 : ℚ) • x → In 16 w → In 16 w' → False := by
    rintro w _ rfl h1 h2
    obtain ⟨θ, hθ, hp⟩ := pick {w}
    have hp := fun z hz => hp w (by simp) z hz
    refine D4 ((16 : ℚ) • (e + θ + w)) (by exact_mod_cast h1 θ hθ) ?_ (hp _ d4).2.1 (hp _ d2).2.1
    have := h2 θ hθ
    convert this using 1; push_cast; module
  have d16 : (16 : ℚ) • x ∈ Dirs x v := by simp [Dirs]
  have no32 : ∀ w w' : V, w' = w + (1 / 2 : ℚ) • x → In 32 w → In 32 w' → False := by
    rintro w _ rfl h1 h2
    obtain ⟨θ, hθ, hp⟩ := pick {w}
    have hp := fun z hz => hp w (by simp) z hz
    have s0 : (32 : ℚ) • (e + θ + w) ∈ S := by exact_mod_cast h1 θ hθ
    have s1 := step_mem s0 (z := (16 : ℚ) • x) (by have := h2 θ hθ; convert this using 1; push_cast; module) (hp _ d16).2.2
    exact D8 _ s0 (by convert s1 using 2; module) (hp _ d8).2.2 (hp _ d4).2.2 (hp _ d2).2.2
  -- the midpoint rule
  have rule : ∀ n ∈ ({3, 4} : Set ℕ), ∀ p' ∈ ({1, q} : Set ℕ), ∀ w₁ ∈ ({v, (1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x)} : Set V),
      ∀ w₂ ∈ ({0, x} : Set V), In (2 ^ n) w₁ → In p' w₂ → ∀ w ∈ 𝒲, w = (1 / 2 : ℚ) • (w₁ + w₂) → In (2 ^ n) w ∨ In (2 * 2 ^ n) w := by
    intro n hn p' hp' w₁ h₁ w₂ h₂ hi₁ hi₂ w hw hww
    by_contra hcon
    rw [not_or] at hcon
    have hn' : n = 3 ∨ n = 4 := by simpa using hn
    have o1 := (dec' (2 ^ n) (by rcases hn' with rfl | rfl <;> simp) w hw).resolve_left hcon.1
    have o2 := (dec' (2 * 2 ^ n) (by rcases hn' with rfl | rfl <;> simp) w hw).resolve_left hcon.2
    push_cast at o1 o2
    have hpow : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    have hp5 : p' ≤ 2 ^ n := by
      have h8 : 8 ≤ 2 ^ n := by rcases hn' with rfl | rfl <;> norm_num
      have hp'' : p' = 1 ∨ p' = q := by simpa using hp'
      omega
    have inj : Function.Injective fun θ : V => ((2 : ℚ) ^ n) • (e + θ + w) := fun a b hab => by
      have h1 := smul_right_injective V hpow hab
      exact add_right_injective e (add_left_injective w h1)
    have hcard := hcfA n p' ((2 ^ n / 2 : ℚ) • (w₁ - w₂)) hp5 ((fun θ => ((2 : ℚ) ^ n) • (e + θ + w)) '' Θ3) (by
      rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨o1 θ (subset_mids _ hθ), ?_, ?_, ?_⟩
      · have := o2 θ (subset_mids _ hθ)
        convert this using 2; module
      · have := hi₁ θ hθ
        push_cast at this
        convert this using 1; rw [hww]; module
      · have := hi₂ θ hθ
        convert this using 1
        have e1 : ((2 : ℚ) ^ n) • (e + θ + w) - ((2 : ℚ) ^ n / 2) • (w₁ - w₂) = ((2 : ℚ) ^ n) • (e + θ + w₂) := by
          rw [hww]; module
        rw [e1, smul_smul, div_mul_cancel₀ _ hpow]) (by
      rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩ h
      apply o2 _ ⟨θ, hθ, θ', hθ', rfl⟩
      convert h using 1; module)
    rw [mk_image_eq inj, hc3'] at hcard
    exact absurd ((hk1 v n hn p' hp' w₁ h₁ w₂ h₂).trans_le hkj |>.trans hl1) (not_lt.2 hcard)
  have R0 : ∀ n ∈ ({3, 4} : Set ℕ), ∀ w₁ ∈ ({v, (1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x)} : Set V), In (2 ^ n) w₁ → ∀ w ∈ 𝒲,
      w = (1 / 2 : ℚ) • w₁ → In (2 ^ n) w ∨ In (2 * 2 ^ n) w := fun n hn w₁ h₁ hi₁ w hw hww =>
    rule n hn 1 (by simp) w₁ h₁ 0 (by simp) hi₁ in0 w hw (by rw [hww, add_zero])
  have R1 : ∀ n ∈ ({3, 4} : Set ℕ), ∀ w₁ ∈ ({v, (1 / 2 : ℚ) • v, (1 / 2 : ℚ) • (v + x)} : Set V), In (2 ^ n) w₁ → ∀ w ∈ 𝒲,
      w = (1 / 2 : ℚ) • (w₁ + x) → In (2 ^ n) w ∨ In (2 * 2 ^ n) w := fun n hn w₁ h₁ hi₁ w hw hww =>
    rule n hn q (by simp) w₁ h₁ x (by simp) hi₁ inx w hw hww
  have m3 : (3 : ℕ) ∈ ({3, 4} : Set ℕ) := by simp
  have m4 : (4 : ℕ) ∈ ({3, 4} : Set ℕ) := by simp
  have w1 : (1 / 2 : ℚ) • v ∈ 𝒲 := by simp [𝒲]
  have w2 : (1 / 2 : ℚ) • (v + x) ∈ 𝒲 := by simp [𝒲]
  have w3 : (1 / 4 : ℚ) • v ∈ 𝒲 := by simp [𝒲]
  have w4 : (1 / 4 : ℚ) • (v + x) ∈ 𝒲 := by simp [𝒲]
  have w5 : (1 / 4 : ℚ) • (v + (2 : ℚ) • x) ∈ 𝒲 := by simp [𝒲]
  have w6 : (1 / 4 : ℚ) • (v + (3 : ℚ) • x) ∈ 𝒲 := by simp [𝒲]
  have a0 := R0 3 m3 v (by simp) inv _ w1 rfl
  have a1 := R1 3 m3 v (by simp) inv _ w2 rfl
  norm_num [-smul_add, -one_div] at a0 a1
  have b16 : In 16 ((1 / 2 : ℚ) • v) → In 16 ((1 / 4 : ℚ) • v) ∨ In 16 ((1 / 4 : ℚ) • (v + (2 : ℚ) • x)) := by
    intro h
    have c0 := R0 4 m4 ((1 / 2 : ℚ) • v) (by simp) h _ w3 (by module)
    have c1 := R1 4 m4 ((1 / 2 : ℚ) • v) (by simp) h _ w5 (by module)
    norm_num [-smul_add, -one_div] at c0 c1
    rcases c0 with c0 | c0
    · exact Or.inl c0
    rcases c1 with c1 | c1
    · exact Or.inr c1
    exact (no32 _ _ (by module) c0 c1).elim
  have b16' : In 16 ((1 / 2 : ℚ) • (v + x)) → In 16 ((1 / 4 : ℚ) • (v + x)) ∨ In 16 ((1 / 4 : ℚ) • (v + (3 : ℚ) • x)) := by
    intro h
    have c0 := R0 4 m4 ((1 / 2 : ℚ) • (v + x)) (by simp) h _ w4 (by module)
    have c1 := R1 4 m4 ((1 / 2 : ℚ) • (v + x)) (by simp) h _ w6 (by module)
    norm_num [-smul_add, -one_div] at c0 c1
    rcases c0 with c0 | c0
    · exact Or.inl c0
    rcases c1 with c1 | c1
    · exact Or.inr c1
    exact (no32 _ _ (by module) c0 c1).elim
  rcases a0 with a0 | a0
  · rcases a1 with a1 | a1
    · exact no8 _ _ (by module) a0 a1
    -- `v / 2` at scale 8, `(v + x) / 2` at scale 16
    have c0 := R0 3 m3 ((1 / 2 : ℚ) • v) (by simp) a0 _ w3 (by module)
    have c1 := R1 3 m3 ((1 / 2 : ℚ) • v) (by simp) a0 _ w5 (by module)
    norm_num [-smul_add, -one_div] at c0 c1
    rcases c1 with c1 | c1
    · obtain ⟨θ, hθ, hp⟩ := pick {v, (3 / 4 : ℚ) • v, (5 / 8 : ℚ) • v}
      have s0 : (8 : ℚ) • (e + θ + v) ∈ S := by exact_mod_cast inv θ hθ
      have s1 := step_mem s0 (z := (-4 : ℚ) • v) (by have := a0 θ hθ; convert this using 1; push_cast; module)
        (hp v (by simp) _ (by simp [Dirs])).1
      have s1' : (8 : ℚ) • (e + θ + (3 / 4 : ℚ) • v) ∈ S := by convert s1 using 1; module
      have s2 := step_mem s1' (z := (-2 : ℚ) • v) (by have := a0 θ hθ; convert this using 1; push_cast; module)
        (hp ((3 / 4 : ℚ) • v) (by simp) _ (by simp [Dirs])).1
      have s2' : (8 : ℚ) • (e + θ + (5 / 8 : ℚ) • v) ∈ S := by convert s2 using 1; module
      have s3 := step_mem s0 (z := (4 : ℚ) • x - (6 : ℚ) • v) (by have := c1 θ hθ; convert this using 1; push_cast; module)
        (hp v (by simp) _ (by simp [Dirs])).1
      exact D2 _ s2' (by convert s3 using 1; module) (hp ((5 / 8 : ℚ) • v) (by simp) _ d2).1
    · rcases b16' a1 with b | b
      · exact no16' _ _ (by module) b c1
      · exact no16' _ _ (by module) c1 b
  · rcases a1 with a1 | a1
    swap
    · exact no16 _ _ (by module) a0 a1
    -- `v / 2` at scale 16, `(v + x) / 2` at scale 8
    have c0 := R0 3 m3 ((1 / 2 : ℚ) • (v + x)) (by simp) a1 _ w4 (by module)
    norm_num [-smul_add, -one_div] at c0
    rcases c0 with c0 | c0
    · obtain ⟨θ, hθ, hp⟩ := pick {v, (1 / 4 : ℚ) • ((3 : ℚ) • v + x), (1 / 8 : ℚ) • ((5 : ℚ) • v + x)}
      have s0 : (8 : ℚ) • (e + θ + v) ∈ S := by exact_mod_cast inv θ hθ
      have s1 := step_mem s0 (z := (4 : ℚ) • (x - v)) (by have := a1 θ hθ; convert this using 1; push_cast; module)
        (hp v (by simp) _ (by simp [Dirs])).1
      have s1' : (8 : ℚ) • (e + θ + (1 / 4 : ℚ) • ((3 : ℚ) • v + x)) ∈ S := by convert s1 using 1; module
      have s2 := step_mem s1' (z := (2 : ℚ) • (x - v)) (by have := a1 θ hθ; convert this using 1; push_cast; module)
        (hp ((1 / 4 : ℚ) • ((3 : ℚ) • v + x)) (by simp) _ (by simp [Dirs])).1
      have s3 := step_mem s0 (z := (2 : ℚ) • (x - (3 : ℚ) • v)) (by have := c0 θ hθ; convert this using 1; push_cast; module)
        (hp v (by simp) _ (by simp [Dirs])).1
      have s3' : (8 : ℚ) • (e + θ + (1 / 8 : ℚ) • ((5 : ℚ) • v + x)) ∈ S := by convert s3 using 1; module
      exact D2 _ s3' (by convert s2 using 1; module) (hp ((1 / 8 : ℚ) • ((5 : ℚ) • v + x)) (by simp) _ d2).1
    · rcases b16 a0 with b | b
      · exact no16' _ _ (by module) b c0
      · exact no16' _ _ (by module) c0 b

end Erdos949Singular
