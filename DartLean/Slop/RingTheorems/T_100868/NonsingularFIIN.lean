module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left nonsingular FI-injective rings and the Ikeda–Nakayama condition

All properties are formalized left-handedly: `P_73` is `Z(_R R) = 0`, `P_108` extends
left-linear maps `T → R` (`T` a left ideal) with f.g. image, and `P_106` is
`r(B ∩ C) = r(B) + r(C)` for left ideals `B, C`.

1. *Nonsingularity transports annihilators along essential extensions*
   (`mul_eq_zero_of_isEssentialIn`): if `K ≤ₑ D` and `K a = 0` then `D a = 0`.
   For `x ∈ D` the left ideal `(K : x) = {r | r x ∈ K}` is essential and kills `x a`.
2. *FI splits the annihilator of `D ∩ P` for `P` f.g.* (`split_of_fg`): for
   `a ∈ r(D ∩ P)`, `u + v ↦ v a` (`u ∈ D`, `v ∈ P`) is a well-defined left-linear map on `D + P`
   with f.g. image `P a`; its extension is right multiplication by some `c`, so
   `a = c + (a - c) ∈ r(D) + r(P)`.
3. *Assembly* (`P_106_left_of_essentiallyFG`): suppose every left ideal `C` has
   a f.g. left ideal `P` with `C, P ≤ₑ X` for a common `X`.  For `a ∈ r(B ∩ C)`:
   `B ∩ C ≤ₑ B ∩ X`, so `a ∈ r(B ∩ X) ⊆ r(B ∩ P)` (step 1); step 2 splits `a = b + c` with
   `c ∈ r(P) = r(X) ⊆ r(C)` (step 1 again).

Finite left uniform dimension (`P_85`) supplies the f.g. `P` (`P ≤ₑ C`, `X = C`,
`exists_fg_isEssentialIn`), giving `P_106_left_of_P_73_left_of_P_85_left_of_P_108_left`. -/

variable {R : Type u} [Ring R]

namespace NonsingularFIIN

/-- Intersections of essential extensions are essential. -/
theorem isEssentialIn_inf {N D N' D' : Ideal R} (h : IsEssentialIn N D)
    (h' : IsEssentialIn N' D') : IsEssentialIn (N ⊓ N') (D ⊓ D') := by
  refine ⟨inf_le_inf h.1 h'.1, fun K hK hK0 hcon => ?_⟩
  have h1 : N ⊓ K ≠ ⊥ := h.2 K (hK.trans inf_le_left) hK0
  have h2 : N' ⊓ (N ⊓ K) ≠ ⊥ :=
    h'.2 _ (inf_le_right.trans (hK.trans inf_le_right)) h1
  exact h2 (by rw [← hcon]; ac_rfl)

/-- **Step 1.** In a left nonsingular ring, if `K ≤ₑ D` and `K a = 0`, then `D a = 0`. -/
theorem mul_eq_zero_of_isEssentialIn (hns : IsLeftNonsingular R) {K D : Ideal R}
    (h : IsEssentialIn K D) {a : R} (ha : ∀ x ∈ K, x * a = 0) : ∀ x ∈ D, x * a = 0 := by
  intro x hx
  refine hns (x * a) ?_
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R x
  have hf : ∀ r : R, f r ∈ D := fun r => by
    simpa [f, LinearMap.toSpanSingleton_apply, smul_eq_mul] using D.smul_mem r hx
  refine IsEssential.mono (fun r hr => ?_) (isEssential_comap_of_isEssentialIn f h hf)
  have hr' : r * x ∈ K := by simpa [f, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hr
  rw [mem_leftAnnihilator_singleton, ← mul_assoc]
  exact ha _ hr'

/-- **Step 2.** In a left FI-injective ring, `r(D ∩ P) = r(D) + r(P)` whenever `P` is f.g. -/
theorem split_of_fg (hfi : P_108.left R) {D P : Ideal R} (hP : P.FG) {a : R}
    (ha : ∀ x ∈ D ⊓ P, x * a = 0) :
    ∃ b c : R, (∀ x ∈ D, x * b = 0) ∧ (∀ x ∈ P, x * c = 0) ∧ a = b + c := by
  classical
  set T : Ideal R := D ⊔ P
  have hdec : ∀ x : T, ∃ v : R, v ∈ P ∧ (x : R) - v ∈ D := fun x => by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp x.property
    exact ⟨v, hv, by rw [← huv, add_sub_cancel_right]; exact hu⟩
  -- well-definedness: two `P`-components of the same element differ by an element of `D ∩ P`
  have hwd : ∀ (x : R) (v v' : R), v ∈ P → x - v ∈ D → v' ∈ P → x - v' ∈ D →
      v * a = v' * a := by
    intro x v v' hv hxv hv' hxv'
    have hmem : v - v' ∈ D ⊓ P :=
      ⟨by simpa using D.sub_mem hxv' hxv, P.sub_mem hv hv'⟩
    have := ha _ hmem
    rwa [sub_mul, sub_eq_zero] at this
  let φ : T →ₗ[R] R :=
    { toFun := fun x => (hdec x).choose * a
      map_add' := fun x y => by
        obtain ⟨hvx, hdx⟩ := (hdec x).choose_spec
        obtain ⟨hvy, hdy⟩ := (hdec y).choose_spec
        obtain ⟨hv, hd⟩ := (hdec (x + y)).choose_spec
        rw [← add_mul]
        refine hwd _ _ _ hv hd (P.add_mem hvx hvy) ?_
        have := D.add_mem hdx hdy
        rw [Submodule.coe_add]
        convert this using 1
        abel
      map_smul' := fun r x => by
        obtain ⟨hvx, hdx⟩ := (hdec x).choose_spec
        obtain ⟨hv, hd⟩ := (hdec (r • x)).choose_spec
        rw [RingHom.id_apply, smul_eq_mul, ← mul_assoc]
        refine hwd _ _ _ hv hd (P.smul_mem r hvx) ?_
        have := D.smul_mem r hdx
        rw [Submodule.coe_smul]
        convert this using 1
        simp [smul_eq_mul, mul_sub] }
  have hφP : ∀ (v : R) (hv : v ∈ P), φ ⟨v, Submodule.mem_sup_right hv⟩ = v * a := by
    intro v hv
    obtain ⟨hv', hd⟩ := (hdec ⟨v, Submodule.mem_sup_right hv⟩).choose_spec
    exact hwd v _ v hv' hd hv (by simp)
  have hφD : ∀ (u : R) (hu : u ∈ D), φ ⟨u, Submodule.mem_sup_left hu⟩ = 0 := by
    intro u hu
    obtain ⟨hv', hd⟩ := (hdec ⟨u, Submodule.mem_sup_left hu⟩).choose_spec
    change _ * a = 0
    rw [hwd u _ 0 hv' hd P.zero_mem (by simpa using hu), zero_mul]
  have hrange : LinearMap.range φ = Submodule.map (LinearMap.toSpanSingleton R R a) P := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hv, -⟩ := (hdec x).choose_spec
      exact ⟨_, hv, by simp [φ, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, Submodule.mem_sup_right hv⟩, by
        rw [hφP v hv]; simp [LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  obtain ⟨g, hg⟩ := hfi T φ
    (hrange ▸ Submodule.FG.map (LinearMap.toSpanSingleton R R a) hP)
  have hgx : ∀ x : R, g x = x * g 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨g 1, a - g 1, fun u hu => ?_, fun v hv => ?_, by abel⟩
  · rw [← hgx, hg u (Submodule.mem_sup_left hu), hφD u hu]
  · rw [mul_sub, ← hgx, hg v (Submodule.mem_sup_right hv), hφP v hv, sub_self]

/-- **Step 3.** A left nonsingular, left FI-injective ring in which every left ideal `C` is
"essentially f.g." (a f.g. `P` and `C` are both essential in some `X`) is left
Ikeda–Nakayama. -/
theorem P_106_left_of_essentiallyFG (hns : IsLeftNonsingular R) (hfi : P_108.left R)
    (hC : ∀ C : Ideal R, ∃ P X : Ideal R, P.FG ∧ IsEssentialIn C X ∧ IsEssentialIn P X) :
    P_106.left R := by
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨P, X, hPfg, hCX, hPX⟩ := hC C
    have hBX : ∀ x ∈ B ⊓ X, x * a = 0 :=
      mul_eq_zero_of_isEssentialIn hns
        (isEssentialIn_inf ⟨le_rfl, fun K hK hK0 => by rwa [inf_eq_right.mpr hK]⟩ hCX) ha
    obtain ⟨b, c, hb, hc, rfl⟩ := split_of_fg hfi hPfg (D := B) (P := P) fun x hx =>
      hBX x ⟨hx.1, hPX.1 hx.2⟩
    refine ⟨b, c, hb, fun x hx => ?_, rfl⟩
    exact mul_eq_zero_of_isEssentialIn hns hPX hc x (hCX.1 hx)
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

end NonsingularFIIN

open NonsingularFIIN in
/-- *Left nonsingular ∧ finite left uniform dimension ∧ left FI-injective ⟹ left
Ikeda–Nakayama* (`2:73 ∧ 2:85 ∧ 2:108 ⟹ 2:106`).  Every left ideal contains an essential f.g.
left ideal. -/
theorem P_106_left_of_P_73_left_of_P_85_left_of_P_108_left : P_73.left R ∧ P_85.left R ∧ P_108.left R → P_106.left R := by
  rintro ⟨hns, hdim, hfi⟩
  refine P_106_left_of_essentiallyFG hns hfi fun C => ?_
  obtain ⟨P, hPfg, hPC⟩ := exists_fg_isEssentialIn hdim C
  exact ⟨P, C, hPfg, ⟨le_rfl, fun K hK hK0 => by rwa [inf_eq_right.mpr hK]⟩, hPC⟩

end DartLean
