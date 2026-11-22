module

public import DartLean.Slop.RingTheorems.T_100621.VRingSocleDuality
public import DartLean.Slop.Socle.SemiArtinianVRing
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100621` — a right semi-Artinian two-sided V ring is unit-regular

**Citation** (`T_100621/CITE.yaml`): G. Baccella, *Semiartinian V-rings and semiartinian von
Neumann regular rings*, J. Algebra 173 (1995) 587–612, §3, p. 598: "If `R` is a two-sided
SV-ring, then it follows from Theorem 2.7 that `R` has all primitive factor rings artinian; as a
consequence `R` is unit-regular by [Goodearl, *Von Neumann Regular Rings*, Theorem 6.10]."  Here
SV = semi-Artinian V ring, and Baccella's Proposition 2.3 (a right semi-Artinian right V ring is
also left semi-Artinian) shows that right semi-Artinian plus V on both sides already makes `R` a
two-sided SV-ring.  One-sided V does not suffice: Menal–Moncasi's ring (Baccella p. 598) is a
right SV-ring that is not unit-regular.

**Proof formalized** (`SemiArtinianVRingUR.isUnitRegular`, left-handed; no Goodearl 6.10 and no
regularity needed).  Suppose `x` is not unit-regular.  Zorn gives a two-sided ideal `P` maximal
with `x` not unit-regular modulo `P`; in `S = R ⧸ P` the image `x̄` is not unit-regular but is
unit-regular modulo every nonzero ideal.  `S` is left semi-Artinian, V on both sides, semiprime,
so it has a minimal left ideal `S f` (`f` idempotent), and by `VRingDual.finite_leftPart` (the
double-dual argument of `T_100539`) `f S` is finite-dimensional over `D = f S f`, spanned by
`w₁, …, wₙ`.  Each `S wᵢ` is `0` or minimal, so `∑ S wᵢ = S e` with `e` idempotent (Brauer), and
`wᵢ e = wᵢ`.  Hence `e ∈ H = S f S` and `1 - e ∈ P' = r.ann(f S)`, while `H ∩ P' = 0`
(semiprime).  If `P' = 0` then `S = ∑ S wᵢ` is semisimple, hence unit-regular; otherwise `x̄` is
unit-regular modulo `H` and modulo `P'`, and the Chinese-remainder gluing along `1 = e + (1 - e)`
makes it unit-regular in `S`.  Either way `x` is unit-regular modulo `P`, a contradiction.
-/

namespace SemiArtinianVRingUR

open VRingDual

section Glue

variable {S : Type u} [Ring S]

/-- `x` is unit-regular modulo the ideal `I`. -/
def URMod (I : Ideal S) (x : S) : Prop :=
  ∃ u v : S, u * v - 1 ∈ I ∧ v * u - 1 ∈ I ∧ x - x * u * x ∈ I

/-- **Chinese-remainder gluing.**  If `I ∩ J = 0` and `1 = e + (1 - e)` with `e ∈ I`,
`1 - e ∈ J`, then unit-regularity of `x` modulo `I` and modulo `J` makes `x` unit-regular. -/
theorem exists_unit_of_glue {I J : Ideal S} [I.IsTwoSided] [J.IsTwoSided]
    (hIJ : ∀ z, z ∈ I → z ∈ J → z = 0) {e : S} (he : e ∈ I) (he' : 1 - e ∈ J) {x : S}
    (hI : URMod I x) (hJ : URMod J x) : ∃ u : Sˣ, x = x * u * x := by
  obtain ⟨u₁, v₁, h₁, h₂, h₃⟩ := hI
  obtain ⟨u₂, v₂, k₁, k₂, k₃⟩ := hJ
  set u := u₁ + e * (u₂ - u₁)
  set v := v₁ + e * (v₂ - v₁)
  have hu₁ : u - u₁ ∈ I := by
    rw [show u - u₁ = e * (u₂ - u₁) by simp [u]]; exact Ideal.mul_mem_right _ _ he
  have hv₁ : v - v₁ ∈ I := by
    rw [show v - v₁ = e * (v₂ - v₁) by simp [v]]; exact Ideal.mul_mem_right _ _ he
  have hu₂ : u - u₂ ∈ J := by
    rw [show u - u₂ = (1 - e) * (u₁ - u₂) by simp only [u]; noncomm_ring]
    exact Ideal.mul_mem_right _ _ he'
  have hv₂ : v - v₂ ∈ J := by
    rw [show v - v₂ = (1 - e) * (v₁ - v₂) by simp only [v]; noncomm_ring]
    exact Ideal.mul_mem_right _ _ he'
  have key : ∀ (K : Ideal S) [K.IsTwoSided] (u' v' : S), u - u' ∈ K → v - v' ∈ K →
      u' * v' - 1 ∈ K → v' * u' - 1 ∈ K → x - x * u' * x ∈ K →
      u * v - 1 ∈ K ∧ v * u - 1 ∈ K ∧ x - x * u * x ∈ K := by
    intro K _ u' v' hu hv a b c
    refine ⟨?_, ?_, ?_⟩
    · have := add_mem (K.mul_sub_mul_mem hu hv) a
      rwa [sub_add_sub_cancel] at this
    · have := add_mem (K.mul_sub_mul_mem hv hu) b
      rwa [sub_add_sub_cancel] at this
    · have h' : x * u' * x - x * u * x ∈ K :=
        K.mul_sub_mul_mem (K.mul_sub_mul_mem (sub_self x ▸ K.zero_mem) (neg_sub u u' ▸
          K.neg_mem hu)) (sub_self x ▸ K.zero_mem)
      have := add_mem c h'
      rwa [sub_add_sub_cancel] at this
  obtain ⟨a₁, b₁, c₁⟩ := key I u₁ v₁ hu₁ hv₁ h₁ h₂ h₃
  obtain ⟨a₂, b₂, c₂⟩ := key J u₂ v₂ hu₂ hv₂ k₁ k₂ k₃
  have huv : u * v = 1 := sub_eq_zero.mp (hIJ _ a₁ a₂)
  have hvu : v * u = 1 := sub_eq_zero.mp (hIJ _ b₁ b₂)
  exact ⟨⟨u, v, huv, hvu⟩, (sub_eq_zero.mp (hIJ _ c₁ c₂))⟩

end Glue

section Minimal

variable {S : Type u} [Ring S] {f : S}

/-- For `S f` minimal and `w ∈ f S` nonzero, `S w = (S f) w` is minimal. -/
theorem isAtom_span_of_mul_eq (hatom : IsAtom (Ideal.span {f} : Ideal S)) {w : S}
    (hfw : f * w = w) (hw : w ≠ 0) : IsAtom (Ideal.span {w} : Ideal S) := by
  refine ⟨fun h => hw (Ideal.span_singleton_eq_bot.mp h), fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hJ.le haJ)
  rw [smul_eq_mul] at hc
  have hcf : c * f ≠ 0 := fun h => ha0 (by rw [← hc, ← hfw, ← mul_assoc, h, zero_mul])
  have hle : (Ideal.span {c * f} : Ideal S) ≤ Ideal.span {f} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  have heq := (hatom.le_iff.mp hle).resolve_left
    (fun h => hcf (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Submodule.mem_span_singleton_self f : f ∈ Ideal.span {c * f})
  rw [smul_eq_mul] at hd
  have hwJ : w ∈ J := by
    have : w = d * a := by
      rw [← hc]; nth_rewrite 1 [← hfw]; rw [← hd]; simp only [mul_assoc, hfw]
    rw [this]; exact J.mul_mem_left d haJ
  exact hJ.ne (le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hwJ))

/-- In a semiprime two-sided V ring, `f S` is finite-dimensional over
`f S f` whenever `S f` is a minimal left ideal. -/
theorem finite_leftPart (hL : P_75.left S) (hR : P_75.right S)
    (hsemi : ∀ a : S, (∀ r, a * r * a = 0) → a = 0) (hf : IsIdempotentElem f)
    (hatom : IsAtom (Ideal.span {f} : Ideal S)) : Module.Finite hf.Corner (LeftPart hf) := by
  have hf0 : f ≠ 0 := fun h => hatom.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have := DartLean.FiniteLocalRing.corner_nontrivial hf hf0
  let _ : DivisionRing hf.Corner := DivisionRing.ofIsUnitOrEqZero (isUnit_or_eq_zero hf hatom)
  have hatom' := isAtom_span_op hf hatom hsemi
  have : IsSimpleModule S (Ideal.span {f} : Ideal S) := isSimpleModule_iff_isAtom.mpr hatom
  have hB : Module.Baer S (Ideal.span {f} : Ideal S) := P75.baer_of_simple hL
  have : IsSimpleModule Sᵐᵒᵖ (Ideal.span {MulOpposite.op f} : Ideal Sᵐᵒᵖ) :=
    isSimpleModule_iff_isAtom.mpr hatom'
  have hB' : Module.Baer Sᵐᵒᵖ (Ideal.span {MulOpposite.op f} : Ideal Sᵐᵒᵖ) :=
    P75.baer_of_simple hR
  exact DualPair.finite (act hf) (pair hf)
    (fun w w' a => Subtype.ext (by
      change a.val * (w.val + w'.val) = a.val * w.val + a.val * w'.val; rw [mul_add]))
    (fun w d a => Subtype.ext (by
      change a.val * (w.val * d.val) = a.val * w.val * d.val; rw [mul_assoc]))
    (exists_pair_eq hf hatom hB)
    (fun ψ hadd hact => exists_forall_eq_pair hf hatom' hB' ψ hadd hact)

/-- **The splitting idempotent.**  In a semiprime two-sided V ring with `S f` a minimal left
ideal, there is an idempotent `e` with `e` in the two-sided ideal generated by `f`,
`f t (1 - e) = 0` for all `t`, and `S e` a finite sum of minimal left ideals. -/
theorem exists_split (hL : P_75.left S) (hR : P_75.right S)
    (hsemi : ∀ a : S, (∀ r, a * r * a = 0) → a = 0) (hf : IsIdempotentElem f)
    (hatom : IsAtom (Ideal.span {f} : Ideal S)) :
    ∃ (e : S) (T : Finset (Ideal S)), IsIdempotentElem e ∧ (∀ p ∈ T, IsAtom p) ∧
      (⨆ p ∈ T, p) = Ideal.span {e} ∧
      (∀ p ∈ T, ∃ w : S, f * w = w ∧ p = Ideal.span {w}) ∧ ∀ t, f * t * (1 - e) = 0 := by
  classical
  have hfin := finite_leftPart hL hR hsemi hf hatom
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := hf.Corner) (M := LeftPart hf)
  let T : Finset (Ideal S) :=
    (s.filter (fun w => w.val ≠ 0)).image (fun w => Ideal.span {w.val})
  have hT : ∀ p ∈ T, IsAtom p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    exact isAtom_span_of_mul_eq hatom w.mul_val (Finset.mem_filter.mp hw).2
  obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_biSup hsemi T hT
  have hwe : ∀ w ∈ s, w.val * e = w.val := by
    intro w hw
    by_cases h0 : w.val = 0
    · rw [h0, zero_mul]
    · apply (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      rw [← hspan]
      have hmem : Ideal.span {w.val} ∈ T :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h0⟩, rfl⟩
      exact (le_biSup (fun p => p) hmem) (Ideal.subset_span rfl)
  have hann : ∀ a : LeftPart hf, a.val * (1 - e) = 0 := by
    intro a
    have ha : a ∈ Submodule.span hf.Corner (s : Set (LeftPart hf)) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem w hw => rw [mul_sub, mul_one, hwe w hw, sub_self]
    | zero => change (0 : S) * (1 - e) = 0; rw [zero_mul]
    | add a b _ _ ha hb => rw [LeftPart.val_add, add_mul, ha, hb, add_zero]
    | smul d a _ ha => rw [LeftPart.val_smul, mul_assoc, ha, mul_zero]
  refine ⟨e, T, he, hT, hspan, ?_, fun t => ?_⟩
  · intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨w.val, w.mul_val, rfl⟩
  · exact hann (LeftPart.mk hf (f * t) (by rw [← mul_assoc, hf.eq]))

end Minimal

section Main

variable {R : Type u} [Ring R]

/-- **Left semi-Artinian ∧ V ring on both sides ⟹ unit-regular.** -/
theorem isUnitRegular (hsa : P_177.left R) (hL : P_75.left R) (hR : P_75.right R) :
    IsUnitRegular R := by
  classical
  intro x
  by_contra hx
  have hbot : ¬ URMod (⊥ : Ideal R) x := by
    rintro ⟨u, v, h₁, h₂, h₃⟩
    rw [Submodule.mem_bot, sub_eq_zero] at h₁ h₂ h₃
    exact hx ⟨⟨u, v, h₁, h₂⟩, h₃⟩
  -- Zorn: a two-sided ideal `P` maximal with `x` not unit-regular modulo `P`
  let s : Set (Ideal R) := {I | I.IsTwoSided ∧ ¬ URMod I x}
  have hbots : (⊥ : Ideal R) ∈ s := ⟨inferInstance, hbot⟩
  obtain ⟨P, -, hPmax⟩ := zorn_le_nonempty₀ s (fun c hcs hc J hJ => by
    have hne : c.Nonempty := ⟨J, hJ⟩
    have hmem : ∀ z, z ∈ sSup c ↔ ∃ K ∈ c, z ∈ K := fun z =>
      Submodule.mem_sSup_of_directed hne hc.directedOn
    refine ⟨sSup c, ⟨⟨fun {z} b hz => ?_⟩, fun hU => ?_⟩, fun K hK => le_sSup hK⟩
    · obtain ⟨K, hKc, hzK⟩ := (hmem z).mp hz
      have := (hcs hKc).1
      exact (hmem _).mpr ⟨K, hKc, Ideal.mul_mem_right b K hzK⟩
    · obtain ⟨u, v, h₁, h₂, h₃⟩ := hU
      obtain ⟨K₁, hK₁, h₁⟩ := (hmem _).mp h₁
      obtain ⟨K₂, hK₂, h₂⟩ := (hmem _).mp h₂
      obtain ⟨K₃, hK₃, h₃⟩ := (hmem _).mp h₃
      obtain ⟨K₄, hK₄, h14, h24⟩ := hc.directedOn K₁ hK₁ K₂ hK₂
      obtain ⟨K, hK, h4, h3⟩ := hc.directedOn K₄ hK₄ K₃ hK₃
      exact (hcs hK).2 ⟨u, v, h4 (h14 h₁), h4 (h24 h₂), h3 h₃⟩) ⊥ hbots
  have : P.IsTwoSided := hPmax.prop.1
  have hPx : ¬ URMod P x := hPmax.prop.2
  -- the factor ring `S = R ⧸ P`
  set π : R →+* R ⧸ P := Ideal.Quotient.mk P with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hsaS : P_177.left (R ⧸ P) := p177_quotient P hsa
  have hLS : P_75.left (R ⧸ P) := P_75_left_of_surjective π hsurj hL
  have hRS : P_75.right (R ⧸ P) := P_75_right_of_surjective π hsurj hR
  have hsemi : ∀ a : R ⧸ P, (∀ r, a * r * a = 0) → a = 0 := fun a ha => by
    have h' : ∀ r, a * r * a ∈ (⊥ : Ideal (R ⧸ P)) := fun r => by
      rw [ha r]; exact Submodule.zero_mem _
    have := factorSemiprime_of_vRing hLS ⊥ inferInstance a h'
    simpa using this
  -- it suffices to make `π x` unit-regular in `S`
  suffices hS : ∃ u : (R ⧸ P)ˣ, π x = π x * u * π x by
    obtain ⟨u, hu⟩ := hS
    obtain ⟨a, ha⟩ := hsurj (u : R ⧸ P)
    obtain ⟨b, hb⟩ := hsurj (↑u⁻¹ : R ⧸ P)
    refine hPx ⟨a, b, ?_, ?_, ?_⟩ <;> rw [← Ideal.Quotient.eq_zero_iff_mem]
    · change π (a * b - 1) = 0; simp [ha, hb]
    · change π (b * a - 1) = 0; simp [ha, hb]
    · change π (x - x * a * x) = 0; rw [map_sub, map_mul, map_mul, ha, ← hu, sub_self]
  -- `π x` is unit-regular modulo every nonzero two-sided ideal of `S`
  have hmod : ∀ K : Ideal (R ⧸ P), K.IsTwoSided → K ≠ ⊥ → URMod K (π x) := by
    intro K hK hK0
    let J : Ideal R := Ideal.comap π K
    have hJts : J.IsTwoSided := ⟨fun {z} b hz => by
      change π (z * b) ∈ K
      rw [map_mul]; exact Ideal.mul_mem_right _ _ hz⟩
    have hPJ : P ≤ J := fun p hp => by
      change π p ∈ K
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hp]; exact Submodule.zero_mem _
    by_cases hJ : URMod J x
    · obtain ⟨u, v, h₁, h₂, h₃⟩ := hJ
      refine ⟨π u, π v, ?_, ?_, ?_⟩
      · have : π (u * v - 1) ∈ K := h₁
        simpa using this
      · have : π (v * u - 1) ∈ K := h₂
        simpa using this
      · have : π (x - x * u * x) ∈ K := h₃
        simpa using this
    · exfalso
      have hPeq : P = J := hPmax.eq_of_le ⟨hJts, hJ⟩ hPJ
      apply hK0
      rw [Submodule.eq_bot_iff]
      intro k hk
      obtain ⟨r, rfl⟩ := hsurj k
      have hrJ : r ∈ J := hk
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hPeq ▸ hrJ)
  -- `S` is nontrivial
  have : Nontrivial (R ⧸ P) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun hPtop => hPx ⟨0, 0, ?_, ?_, ?_⟩ <;>
      simp [hPtop]
  -- a minimal left ideal `S f`, `f` idempotent
  obtain ⟨M, -, hMne, hmin⟩ := hsaS ⊥ bot_ne_top
  have hatomM : IsAtom M := ⟨hMne, fun b hb => (hmin b bot_le hb.le).resolve_right hb.ne⟩
  obtain ⟨f, hf, hspanf⟩ := exists_isIdempotentElem_biSup hsemi {M}
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hatomM)
  simp only [Finset.mem_singleton, iSup_iSup_eq_left] at hspanf
  have hatom : IsAtom (Ideal.span {f} : Ideal (R ⧸ P)) := hspanf ▸ hatomM
  have hf0 : f ≠ 0 := fun h => hatom.1 (by rw [h, Ideal.span_singleton_eq_bot])
  obtain ⟨e, T, he, hT, hTspan, hTw, h1e⟩ := exists_split hLS hRS hsemi hf hatom
  -- `H = S f S` and `P' = r.ann (f S)`
  let H : Ideal (R ⧸ P) := Ideal.span {z | ∃ a b, z = a * f * b}
  have hHts : H.IsTwoSided := ⟨fun {z} b hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, c, rfl⟩ := hz
      exact Ideal.subset_span ⟨a, c * b, by simp only [mul_assoc]⟩
    | zero => simp
    | add z z' _ _ hz hz' => rw [add_mul]; exact Ideal.add_mem _ hz hz'
    | smul c z _ hz =>
      rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hz⟩
  let P' : Ideal (R ⧸ P) :=
    { carrier := {z | ∀ t, f * t * z = 0}
      add_mem' := fun {a b} ha hb t => by rw [mul_add, ha t, hb t, add_zero]
      zero_mem' := fun t => mul_zero _
      smul_mem' := fun c z hz t => by
        rw [smul_eq_mul]
        have := hz (t * c)
        simpa only [mul_assoc] using this }
  have hP'ts : P'.IsTwoSided := ⟨fun {z} b hz t => by
    rw [← mul_assoc, show f * t * z = 0 from hz t, zero_mul]⟩
  have hHP' : ∀ z, z ∈ H → z ∈ P' → z = 0 := by
    intro z hzH hzP
    have hkill : ∀ y ∈ H, y * z = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, b, rfl⟩ := hy
        have h := hzP b
        simp only [mul_assoc] at h ⊢
        rw [h, mul_zero]
      | zero => rw [zero_mul]
      | add y y' _ _ hy hy' => rw [add_mul, hy, hy', add_zero]
      | smul c y _ hy => rw [smul_eq_mul, mul_assoc, hy, mul_zero]
    exact hsemi z fun r => hkill _ (Ideal.mul_mem_right _ _ hzH)
  have heH : e ∈ H := by
    have hle : (⨆ p ∈ T, p) ≤ H := iSup₂_le fun p hp => by
      obtain ⟨w, hfw, rfl⟩ := hTw p hp
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨1, w, by rw [one_mul, hfw]⟩
    exact hle (hTspan ▸ Ideal.subset_span rfl)
  have h1eP' : 1 - e ∈ P' := h1e
  by_cases hP'0 : P' = ⊥
  · -- `S = S e` is a finite sum of minimal left ideals: semisimple
    have he1 : e = 1 := by
      have : 1 - e = 0 := by rw [hP'0] at h1eP'; exact h1eP'
      exact (sub_eq_zero.mp this).symm
    have htop : (⨆ p ∈ T, p) = ⊤ := by rw [hTspan, he1, Ideal.span_singleton_one]
    have : IsSemisimpleModule (R ⧸ P) (R ⧸ P) :=
      isSemisimpleModule_of_isSemisimpleModule_submodule (s := (T : Set (Ideal (R ⧸ P))))
        (p := id) (fun p hp => by
          have : IsSimpleModule (R ⧸ P) p := isSimpleModule_iff_isAtom.mpr (hT p hp)
          exact (inferInstance : IsSemisimpleModule (R ⧸ P) p)) htop
    have : IsSemisimpleRing (R ⧸ P) := this
    exact isUnitRegular_of_isSemisimpleRing (R ⧸ P) (π x)
  · have hH0 : H ≠ ⊥ := fun h => hf0 (by
      have : f ∈ H := Ideal.subset_span ⟨1, 1, by rw [one_mul, mul_one]⟩
      rw [h] at this; exact this)
    exact exists_unit_of_glue hHP' heH h1eP' (hmod H hHts hH0) (hmod P' hP'ts hP'0)

end Main

end SemiArtinianVRingUR

variable {R : Type u} [Ring R]

/-- **T_100621** (side codes `3 ∧ 1 ⟹ 0`): *right semi-Artinian ∧ V ring on both sides ⟹
unit-regular*. -/
@[dart_ring_theorem]
theorem T_100621 : P_177.right R ∧ (P_75.left R ∧ P_75.right R) → P_13 R := by
  rintro ⟨hsa, hL, hR⟩
  have h : IsUnitRegular Rᵐᵒᵖ := SemiArtinianVRingUR.isUnitRegular (R := Rᵐᵒᵖ) hsa hR
    ((RingProperty.left_iff_right_op R).mp hL)
  exact (SymmetricRingProperty.symmetric_iff R P_13).mpr h

/-- Mirror of **T_100621** (side codes `2 ∧ 1 ⟹ 0`): *left semi-Artinian ∧ V ring on both sides ⟹
unit-regular*. -/
theorem T_100621_left : P_177.left R ∧ (P_75.left R ∧ P_75.right R) → P_13 R := by
  rintro ⟨hsa, hL, hR⟩
  exact SemiArtinianVRingUR.isUnitRegular hsa hL hR

end DartLean
