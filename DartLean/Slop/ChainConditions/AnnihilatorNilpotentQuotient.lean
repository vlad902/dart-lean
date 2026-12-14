module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.NCAdicCompletion.Comparison
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

/-! # Annihilator chain conditions modulo a nilpotent ideal

For a square-zero ideal `J`, the intersection of its two double annihilators is square-zero
and contains `J`. The two annihilator quotients preserve the chain conditions by pulling back
annihilators. Their product therefore gives the chain conditions on the quotient by the
intersection. In a semiprime quotient the intersection maps to zero, so applying this step to
the last power of the nilpotent kernel decreases the nilpotence exponent.
-/

namespace DartLean.AnnihilatorNilpotentQuotient

universe u v
variable {R : Type u} [Ring R] {S : Type v} [Ring S]

private theorem left_of_injective (f : R →+* S) (hf : Function.Injective f)
    (h : P_89.left S) : P_89.left R := by
  intro A hA hmono
  choose X hX using hA
  let Y (n : ℕ) := ⋃ k : {k : ℕ // n ≤ k}, f '' X k
  have monoAnn : ∀ n, (leftAnnihilator (Y n) : Set S) ⊆ leftAnnihilator (Y (n + 1)) := by
    intro n x hx z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact hx z (Set.mem_iUnion.mpr ⟨⟨k, le_trans (Nat.le_succ n) k.property⟩, hk⟩)
  have pre (n : ℕ) : f ⁻¹' (leftAnnihilator (Y n) : Set S) = A n := by
    ext x
    constructor
    · intro hx
      rw [hX n]
      intro z hz
      apply hf
      rw [map_mul, map_zero]
      exact hx _ (Set.mem_iUnion.mpr ⟨⟨n, le_rfl⟩, ⟨z, hz, rfl⟩⟩)
    · intro hx z hz
      obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      have hxk := (monotone_nat_of_le_succ hmono) k.property hx
      rw [hX k] at hxk
      rw [← map_mul, hxk y hy, map_zero]
  obtain ⟨n, hn⟩ := h (fun n => leftAnnihilator (Y n)) (fun n => ⟨Y n, rfl⟩) monoAnn
  refine ⟨n, ?_⟩
  rw [← pre n, ← pre (n + 1)]
  exact Set.preimage_mono hn

private theorem left_prod {T : Type*} [Ring T]
    (hR : P_89.left R) (hS : P_89.left T) : P_89.left (R × T) := by
  intro A hA hmono
  choose X hX using hA
  let B (n : ℕ) := leftAnnihilator (Prod.fst '' X n)
  let C (n : ℕ) := leftAnnihilator (Prod.snd '' X n)
  have heq (n : ℕ) (x : R × T) : x ∈ A n ↔ x.1 ∈ B n ∧ x.2 ∈ C n := by
    rw [hX n]
    constructor
    · intro hx
      exact ⟨fun z hz => by obtain ⟨y, hy, he⟩ := hz; rw [← he]; exact congrArg Prod.fst (hx y hy),
        fun z hz => by obtain ⟨y, hy, he⟩ := hz; rw [← he]; exact congrArg Prod.snd (hx y hy)⟩
    · rintro ⟨hx, hy⟩ z hz
      exact Prod.ext (hx _ ⟨z, hz, rfl⟩) (hy _ ⟨z, hz, rfl⟩)
  let b : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun n => ⟨B n, _, rfl⟩, monotone_nat_of_le_succ fun n x hx =>
      ((heq (n + 1) (x, 0)).mp (hmono n ((heq n (x, 0)).mpr ⟨hx, zero_mem _⟩))).1⟩
  let c : ℕ →o LeftAnnihilatorPoset T :=
    ⟨fun n => ⟨C n, _, rfl⟩, monotone_nat_of_le_succ fun n x hx =>
      ((heq (n + 1) (0, x)).mp (hmono n ((heq n (0, x)).mpr ⟨zero_mem _, hx⟩))).2⟩
  let := wellFoundedGT_leftAnnihilatorPoset hR
  let := wellFoundedGT_leftAnnihilatorPoset hS
  obtain ⟨i, hi⟩ := WellFoundedGT.monotone_chain_condition b
  obtain ⟨j, hj⟩ := WellFoundedGT.monotone_chain_condition c
  let n := max i j
  have hb : b (n + 1) = b n :=
    (hi _ (le_trans (le_max_left _ _) (Nat.le_succ _))).symm.trans (hi _ (le_max_left _ _))
  have hc : c (n + 1) = c n :=
    (hj _ (le_trans (le_max_right _ _) (Nat.le_succ _))).symm.trans (hj _ (le_max_right _ _))
  refine ⟨n, fun x hx => (heq n x).mpr ?_⟩
  obtain ⟨hxb, hxc⟩ := (heq (n + 1) x).mp hx
  have hb' : B (n + 1) = B n := congrArg Subtype.val hb
  have hc' : C (n + 1) = C n := congrArg Subtype.val hc
  exact ⟨hb' ▸ hxb, hc' ▸ hxc⟩

open scoped Pointwise

/-- Annihilators in a quotient by a left annihilator pull back to left annihilators. -/
theorem preimage_leftAnnihilator_quotient {I : Ideal R} [I.IsTwoSided] {X : Set R}
    (hI : I = leftAnnihilator X) (Y : Set (R ⧸ I)) :
    Ideal.Quotient.mk I ⁻¹' (leftAnnihilator Y : Set (R ⧸ I)) =
      leftAnnihilator ((Ideal.Quotient.mk I ⁻¹' Y) * X) := by
  let f := Ideal.Quotient.mk I
  ext x
  change (∀ y ∈ Y, f x * y = 0) ↔ ∀ z ∈ (f ⁻¹' Y) * X, x * z = 0
  constructor
  · intro hx z hz
    obtain ⟨y, hy, k, hk, rfl⟩ := Set.mem_mul.mp hz
    rw [← mul_assoc]
    have hxy : x * y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hx _ hy)
    rw [hI] at hxy
    exact hxy k hk
  · intro hx y hy
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI]
    exact fun k hk => by rw [mul_assoc]; exact hx _ (Set.mul_mem_mul hy hk)

/-- ACC on left annihilators descends through a quotient by a two-sided left annihilator. -/
theorem P_89_left_quotient_leftAnnihilator (h : P_89.left R) {I : Ideal R} [I.IsTwoSided]
    {X : Set R} (hI : I = leftAnnihilator X) : P_89.left (R ⧸ I) := by
  intro A hA hmono
  let f := Ideal.Quotient.mk I
  obtain ⟨n, hn⟩ := h (fun n => f ⁻¹' A n) (fun n => by
    obtain ⟨Y, hY⟩ := hA n
    exact ⟨(f ⁻¹' Y) * X, hY ▸ preimage_leftAnnihilator_quotient hI Y⟩)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hn hx

/-- ACC on left annihilators descends through the annihilator of a left ideal. -/
theorem P_89_left_quotient_annihilator (h : P_89.left R) (Y : Ideal R) :
    P_89.left (R ⧸ Y.annihilator) :=
  P_89_left_quotient_leftAnnihilator h (leftAnnihilator_eq_annihilator Y).symm

private theorem right_of_quot_leftAnn (h : P_89.right R) (I K : Ideal R) [I.IsTwoSided]
    (hI : I = leftAnnihilator (K : Set R)) : P_89.right (R ⧸ I) := by
  apply T_120.mpr
  intro A hA hmono
  let f := Ideal.Quotient.mk I
  have pre (n : ℕ) : ∃ X : Set R, f ⁻¹' A n = leftAnnihilator X := by
    obtain ⟨Y, hY⟩ := hA n
    rw [hY]
    exact ⟨(f ⁻¹' Y) * (K : Set R), preimage_leftAnnihilator_quotient hI Y⟩
  obtain ⟨n, hn⟩ := T_120.mp h (fun n => f ⁻¹' A n) (fun n => pre n)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hn hx


/-- ACC on left annihilators descends through a quotient by a right annihilator.
Use the equivalent DCC on right annihilators and pull this chain back. -/
theorem P_89_left_quotient_rightAnnihilator (h : P_89.left R) {I K : Ideal R}
    [I.IsTwoSided] [K.IsTwoSided] (hI : I = rightAnnihilatorIdeal K) :
    P_89.left (R ⧸ I) := by
  apply T_120.accLann_iff_dccRann.mpr
  intro A hA hmono
  let f := Ideal.Quotient.mk I
  have pre (Y : Set (R ⧸ I)) :
      f ⁻¹' T_120.rann Y = T_120.rann ((K : Set R) * (f ⁻¹' Y)) := by
    ext x
    change (∀ y ∈ Y, y * f x = 0) ↔ ∀ z ∈ (K : Set R) * (f ⁻¹' Y), z * x = 0
    constructor
    · intro hx z hz
      obtain ⟨k, hk, y, hy, rfl⟩ := Set.mem_mul.mp hz
      have hyx : y * x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hx _ hy)
      rw [hI, mem_rightAnnihilatorIdeal] at hyx
      rw [mul_assoc]
      exact hyx k hk
    · intro hx y hy
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [hI, mem_rightAnnihilatorIdeal]
      exact fun k hk => by rw [← mul_assoc]; exact hx _ (Set.mul_mem_mul hk hy)
  obtain ⟨n, hn⟩ := T_120.accLann_iff_dccRann.mp h (fun n => f ⁻¹' A n) (fun n => by
    obtain ⟨Y, hY⟩ := hA n
    exact ⟨(K : Set R) * (f ⁻¹' Y), hY ▸ pre Y⟩)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hn hx

open MulOpposite

private theorem both_of_quot_rightAnn (hl : P_89.left R) (hr : P_89.right R)
    (I K : Ideal R) [I.IsTwoSided] [K.IsTwoSided]
    (hI : I = rightAnnihilatorIdeal K) :
    P_89.left (R ⧸ I) ∧ P_89.right (R ⧸ I) := by
  let f := (Ideal.Quotient.mk I).op
  let K' : Ideal Rᵐᵒᵖ := (RingHom.ker (Ideal.Quotient.mk K).op)
  have heq : RingHom.ker f = leftAnnihilator (K' : Set Rᵐᵒᵖ) := by
    ext x
    change f x = 0 ↔ _
    rw [← unop_inj]
    change Ideal.Quotient.mk I x.unop = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, mem_rightAnnihilatorIdeal, mem_leftAnnihilator]
    constructor
    · intro hx y hy
      apply unop_injective
      exact hx y.unop (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop hy))
    · intro hx y hy
      have hy' : op y ∈ K' :=
        unop_injective (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
      exact congrArg unop (hx (op y) hy')
  let e := f.quotientKerEquivOfSurjective (fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨op x, congrArg op hx⟩)
  have hl' : P_89.left (R ⧸ I)ᵐᵒᵖ :=
    P_89.well_defined e (P_89_left_quotient_leftAnnihilator hr heq)
  exact ⟨P_89_left_quotient_rightAnnihilator hl hI, hl'⟩

private theorem both_of_quot_inf (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided] [(A ⊓ B).IsTwoSided]
    (hA : P_89.left (R ⧸ A) ∧ P_89.right (R ⧸ A))
    (hB : P_89.left (R ⧸ B) ∧ P_89.right (R ⧸ B)) :
    P_89.left (R ⧸ (A ⊓ B)) ∧ P_89.right (R ⧸ (A ⊓ B)) := by
  let f := (Ideal.Quotient.factor (inf_le_left : A ⊓ B ≤ A)).prod
    (Ideal.Quotient.factor (inf_le_right : A ⊓ B ≤ B))
  have hf : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  let e : ((R ⧸ A) × (R ⧸ B))ᵐᵒᵖ ≃+* (R ⧸ A)ᵐᵒᵖ × (R ⧸ B)ᵐᵒᵖ :=
    { toFun := fun x => (op x.unop.1, op x.unop.2)
      invFun := fun x => op (x.1.unop, x.2.unop)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨left_of_injective f hf (left_prod hA.1 hB.1),
    left_of_injective (e.toRingHom.comp f.op)
      (e.injective.comp fun _ _ h => unop_injective (hf (congrArg unop h)))
      (left_prod hA.2 hB.2)⟩


private theorem both_of_quot_sqZero_ann (hl : P_89.left R) (hr : P_89.right R)
    (J : Ideal R) [J.IsTwoSided] (hJ : J * J = ⊥) :
    ∃ (D : Ideal R) (_ : D.IsTwoSided),
      J ≤ D ∧ D * D = ⊥ ∧ P_89.left (R ⧸ D) ∧ P_89.right (R ⧸ D) := by
  let L : Ideal R := leftAnnihilator (J : Set R)
  let K := rightAnnihilatorIdeal J
  let : L.IsTwoSided := ⟨fun b ha _ hj => by
    rw [mul_assoc]; exact ha _ (J.mul_mem_left b hj)⟩
  let : K.IsTwoSided := ⟨fun b ha _ hj => by
    rw [← mul_assoc, ha _ hj, zero_mul]⟩
  let A : Ideal R := leftAnnihilator (K : Set R)
  let B := rightAnnihilatorIdeal L
  let : A.IsTwoSided := ⟨fun b ha _ hk => by
    rw [mul_assoc]; exact ha _ (K.mul_mem_left b hk)⟩
  let : B.IsTwoSided := ⟨fun b ha _ hl => by
    rw [← mul_assoc, ha _ hl, zero_mul]⟩
  let D := A ⊓ B
  let : D.IsTwoSided := ⟨fun b ha => ⟨A.mul_mem_right b ha.1, B.mul_mem_right b ha.2⟩⟩
  have hL : J ≤ L := fun x hx y hy => by
    have := Ideal.mul_mem_mul hx hy
    rwa [hJ, Submodule.mem_bot] at this
  have hJK : J ≤ K := fun x hx y hy => by
    have := Ideal.mul_mem_mul hy hx
    rwa [hJ, Submodule.mem_bot] at this
  refine ⟨D, inferInstance, ?_, ?_, both_of_quot_inf A B
    ⟨P_89_left_quotient_leftAnnihilator hl (I := A) (X := (K : Set R)) rfl, right_of_quot_leftAnn hr A K rfl⟩
    (both_of_quot_rightAnn hl hr B L rfl)⟩
  · intro x hx
    exact ⟨fun _ hy => hy _ hx, fun _ hy => hy _ hx⟩
  · refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy => ?_) bot_le
    simpa only [Submodule.mem_bot] using hx.1 y (fun z hz => hy.2 z (hL hz))

/-- Both annihilator ACCs pass to a semiprime quotient with nilpotent kernel. -/
theorem both_of_quotient (hl : P_89.left R) (hr : P_89.right R)
    (N : Ideal R) [N.IsTwoSided] (hN : IsNilpotent N) (hs : P_11 (R ⧸ N)) :
    P_89.left (R ⧸ N) ∧ P_89.right (R ⧸ N) := by
  obtain ⟨n, hn⟩ := hN
  rw [Ideal.zero_eq_bot] at hn
  induction n generalizing R with
  | zero =>
    have : (⊤ : Ideal R) = ⊥ := by simpa [Submodule.pow_zero, Ideal.one_eq_top] using hn
    have : Subsingleton (R ⧸ N) := by
      have hR : Subsingleton R := ⟨fun a b => by
        have h (x : R) : x = 0 := by simpa only [Submodule.mem_bot] using (this ▸ Submodule.mem_top : x ∈ (⊥ : Ideal R))
        rw [h a, h b]⟩
      exact Function.Surjective.subsingleton Ideal.Quotient.mk_surjective
    constructor <;> intro f hf hm <;> refine ⟨0, ?_⟩ <;> intro x hx
    · obtain ⟨X, hX⟩ := hf 0
      rw [hX]
      exact fun _ _ => Subsingleton.elim _ _
    · obtain ⟨X, hX⟩ := hf 0
      rw [hX]
      exact fun _ _ => Subsingleton.elim _ _
  | succ n ih =>
    cases n with
    | zero =>
      have hN0 : N = ⊥ := by simpa only [Nat.zero_add, Submodule.pow_one] using hn
      subst N
      exact ⟨P_89.well_defined (RingEquiv.quotientBot R).symm hl,
        P_89.well_defined (RingEquiv.quotientBot R).symm.op hr⟩
    | succ n =>
      let J := N ^ (n + 1)
      have hJ : J * J = ⊥ := by
        change N ^ (n + 1) * N ^ (n + 1) = ⊥
        rw [← Ideal.IsTwoSided.pow_add]
        exact le_antisymm ((Ideal.pow_le_pow_right (by omega)).trans hn.le) bot_le
      obtain ⟨D, hDinst, hJD, hD2, hdL, hdR⟩ := both_of_quot_sqZero_ann hl hr J hJ
      let := hDinst
      let f := Ideal.Quotient.mk D
      have hDN : D ≤ N := by
        intro x hx
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply hs
        intro y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_mul, ← map_mul]
        have hmem := Ideal.mul_mem_mul (D.mul_mem_right r hx) hx
        rw [hD2, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
      let g := Ideal.Quotient.factor hDN
      have hker : RingHom.ker g = N.map f := by
        ext x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective]
        refine ⟨fun hr => ⟨r, hr, rfl⟩, ?_⟩
        rintro ⟨x, hx, hxr⟩
        have hsub : r - x ∈ D := Ideal.Quotient.eq_zero_iff_mem.mp
          (by rw [map_sub, ← hxr, sub_self])
        exact sub_add_cancel r x ▸ N.add_mem (hDN hsub) hx
      have hpow : RingHom.ker g ^ (n + 1) = ⊥ := by
        rw [hker, ← NCAdicCompletion.map_pow_of_surjective N f Ideal.Quotient.mk_surjective]
        exact le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          by simpa only [Ideal.mem_comap, Submodule.mem_bot] using
            (Ideal.Quotient.eq_zero_iff_mem.mpr (hJD hx))) bot_le
      let e := g.quotientKerEquivOfSurjective (fun x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨f r, rfl⟩)
      obtain ⟨hL, hR⟩ := ih hdL hdR (RingHom.ker g) (P_11.well_defined e.symm hs) hpow
      exact ⟨P_89.well_defined e hL, P_89.well_defined e.op hR⟩

end DartLean.AnnihilatorNilpotentQuotient
