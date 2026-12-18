module

public import DartLean.Slop.FPF.FPFQuotRing
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.Annihilators.ACCAnnihilator

@[expose] public section

/-! # Goldie conditions for a subring of its Noetherian ring of fractions

Left fractions transfer the bound on independent families of left ideals and
the ACC on left annihilators. Apply the same arguments to the opposite for
right fractions.
-/

universe u

namespace DartLean

namespace GoldieOrder

variable {R Q : Type*} [Ring R] [Ring Q] {ι : R →+* Q}

private theorem common_left_multiple
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a)
    {s t : R} (hs : IsUnit (ι s)) (ht : IsUnit (ι t)) :
    ∃ c e d : R, IsUnit (ι d) ∧ ι c * ι s = ι d ∧ ι e * ι t = ι d := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  let q : Fin 2 → Q := ![↑(u⁻¹), ↑(v⁻¹)]
  obtain ⟨d, hd, hq⟩ := TwoSidedOrder.exists_left_denom hfrac q
  obtain ⟨c, hc⟩ := hq 0
  obtain ⟨e, he⟩ := hq 1
  change ι d * (↑(u⁻¹) : Q) = ι c at hc
  change ι d * (↑(v⁻¹) : Q) = ι e at he
  refine ⟨c, e, d, hd, ?_, ?_⟩
  · rw [← hc, ← hu, mul_assoc, Units.inv_mul, mul_one]
  · rw [← he, ← hv, mul_assoc, Units.inv_mul, mul_one]

private theorem exists_left_denom_of_mem_span
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a)
    (I : Ideal R) {x : Q} (hx : x ∈ Submodule.span Q (ι '' (I : Set R))) :
    ∃ a ∈ I, ∃ s : R, IsUnit (ι s) ∧ ι s * x = ι a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, 1, by simp⟩
  | zero => exact ⟨0, I.zero_mem, 1, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, s, hs, hsx⟩ := ihx
    obtain ⟨b, hb, t, ht, hty⟩ := ihy
    obtain ⟨c, e, d, hd, hc, he⟩ := common_left_multiple hfrac hs ht
    refine ⟨c * a + e * b, I.add_mem (I.mul_mem_left c ha) (I.mul_mem_left e hb), d, hd, ?_⟩
    calc
      ι d * (x + y) = (ι c * ι s) * x + (ι e * ι t) * y := by rw [hc, he, mul_add]
      _ = ι (c * a + e * b) := by rw [mul_assoc, mul_assoc, hsx, hty, map_add, map_mul, map_mul]
  | smul q x _ ih =>
    obtain ⟨a, ha, s, hs, hsx⟩ := ih
    obtain ⟨u, hu⟩ := hs
    obtain ⟨b, t, ht, htb⟩ := hfrac (q * ↑(u⁻¹))
    have h : q = q * ↑(u⁻¹) * ι s := by
      rw [← hu, mul_assoc, Units.inv_mul, mul_one]
    refine ⟨b * a, I.mul_mem_left b ha, t, ht, ?_⟩
    change ι t * (q * x) = ι (b * a)
    conv_lhs => rw [h]
    rw [mul_assoc (q * ↑(u⁻¹)), hsx, ← mul_assoc, htb, map_mul]

/-- Every independent family of left ideals remains independent under extension
to a ring of left fractions. -/
theorem finiteUniformDimension_of_left_fractions (hinj : Function.Injective ι)
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a)
    [IsNoetherianRing Q] : P_85.left R := by
  rintro ⟨I, hI0, hIind⟩
  let J : ℕ → Submodule Q Q := fun n => Submodule.span Q (ι '' (I n : Set R))
  have hJ0 : ∀ n, J n ≠ ⊥ := fun n => by
    obtain ⟨i, hi, hi0⟩ := (Submodule.ne_bot_iff _).1 (hI0 n)
    exact (Submodule.ne_bot_iff _).2 ⟨ι i, Submodule.subset_span ⟨i, hi, rfl⟩,
      fun h => hi0 (hinj (h.trans (map_zero ι).symm))⟩
  have hJind : iSupIndep J := by
    rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    let K : Ideal R := ⨆ m, ⨆ (_ : m ≠ n), I m
    have hle : (⨆ m, ⨆ (_ : m ≠ n), J m) ≤ Submodule.span Q (ι '' (K : Set R)) := by
      refine iSup₂_le fun m hm => Submodule.span_mono (Set.image_mono ?_)
      exact SetLike.coe_subset_coe.2 (le_iSup₂ (f := fun m (_ : m ≠ n) => I m) m hm)
    obtain ⟨a, ha, s, hs, hsx⟩ := exists_left_denom_of_mem_span hfrac (I n) hx
    obtain ⟨b, hb, t, ht, htx⟩ := exists_left_denom_of_mem_span hfrac K (hle hx')
    obtain ⟨c, e, d, hd, hc, he⟩ := common_left_multiple hfrac hs ht
    have hda : ι d * x = ι (c * a) := by rw [← hc, mul_assoc, hsx, map_mul]
    have hdb : ι d * x = ι (e * b) := by rw [← he, mul_assoc, htx, map_mul]
    have heq : c * a = e * b := hinj (hda.symm.trans hdb)
    have hdisj := (iSupIndep_def.mp hIind) n
    rw [Submodule.disjoint_def] at hdisj
    have hcK : c * a ∈ K := heq ▸ K.mul_mem_left e hb
    have hz : c * a = 0 := hdisj (c * a) ((I n).smul_mem c ha) hcK
    exact (hd.mul_right_eq_zero).mp (by rw [hda, hz, map_zero])
  have hfin := Submodule.finite_ne_bot_of_iSupIndep hJind
  have hset : {n | J n ≠ ⊥} = Set.univ := Set.eq_univ_of_forall hJ0
  exact Set.infinite_univ (hset ▸ hfin)

/-- Left annihilators extend and contract along a ring of left fractions, so
Noetherianity upstairs bounds their ascending chains downstairs. -/
theorem P_89_left_of_left_fractions (hinj : Function.Injective ι)
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a)
    (hQ : IsNoetherianRing Q) : P_89.left R := by
  intro f hann hmono
  choose X hX using hann
  let J : ℕ → Ideal Q := fun n => leftAnnihilator (ι '' X n)
  have hmem {q : Q} {a s : R} (hs : IsUnit (ι s)) (h : ι s * q = ι a) (n : ℕ) :
      q ∈ J n ↔ a ∈ f n := by
    rw [hX n]
    constructor
    · intro hq x hx
      apply hinj
      rw [map_mul, map_zero, ← h, mul_assoc, hq _ ⟨x, hx, rfl⟩, mul_zero]
    · intro ha
      rintro _ ⟨x, hx, rfl⟩
      exact (hs.mul_right_eq_zero).mp (by rw [← mul_assoc, h, ← map_mul, ha x hx, map_zero])
  have hJ : ∀ n, J n ≤ J (n + 1) := by
    intro n q hq
    obtain ⟨a, s, hs, hsa⟩ := hfrac q
    exact (hmem hs hsa _).mpr (hmono n ((hmem hs hsa _).mp hq))
  have : WellFoundedGT (Ideal Q) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing hQ
  let j : ℕ →o Ideal Q := ⟨J, monotone_nat_of_le_succ hJ⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition j
  refine ⟨n, fun a ha => ?_⟩
  have h := hmem (q := ι a) (a := a) (s := 1) (by simp) (by simp)
  have heq : J n = J (n + 1) := hn (n + 1) (Nat.le_succ n)
  apply (h n).mp
  rw [heq]
  exact (h (n + 1)).mpr ha

/-- A left FPF ring of finite left uniform dimension with ACC on right
annihilators is Goldie on both sides. Its two-sided classical quotient is
QF by Faticoni, so the two Noetherian sides give the bounds on the order. -/
theorem bilateralGoldie_of_finiteDim {R : Type u} [Ring R]
    (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    P_86.left R ∧ P_86.right R := by
  obtain ⟨_⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89
  let Q := FPFQuotRing.QuotRing R
  let i : R →+* Q := FPFQuotRing.ιQ
  have hOrder : TwoSidedOrder.IsOrder i := FPFQuotRing.isOrder_ιQ h79 h85 h89
  have hQ : IsSemiprimaryRing Q := FPFQuotRing.isSemiprimaryRing_quotRing h79 h85 h89
  have hN : IsNoetherianRing Q := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr
    (FPFQuotRing.isArtinianRing_quotRing h79 h85 h89)
  have hNo : IsNoetherianRing Qᵐᵒᵖ := FPFQuotRing.isNoetherianRing_op_quotRing h79 h85 h89
  have hOppInj : Function.Injective i.op := fun a b h =>
    MulOpposite.unop_injective (hOrder.inj (congrArg MulOpposite.unop h))
  have hOppFrac : ∀ q : Qᵐᵒᵖ, ∃ a s : Rᵐᵒᵖ,
      IsUnit (i.op s) ∧ i.op s * q = i.op a := by
    intro q
    obtain ⟨a, s, hs, hsa⟩ := hOrder.right q.unop
    exact ⟨MulOpposite.op a, MulOpposite.op s, hs.op,
      MulOpposite.unop_injective hsa⟩
  exact ⟨⟨h85, wellFoundedGT_leftAnnihilatorPoset
      (P_89_left_of_left_fractions hOrder.inj hOrder.left hN)⟩,
    ⟨finiteUniformDimension_of_left_fractions hOppInj hOppFrac,
      wellFoundedGT_leftAnnihilatorPoset h89⟩⟩

end GoldieOrder

end DartLean
