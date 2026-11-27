module

public import DartLean.Slop.Valuation.TorchUGP
public import DartLean.Slop.Valuation.FGCStructure
public import DartLean.Slop.Localization.LocalizationUGPParity
public import DartLean.Slop.RingTheorems.T_578

@[expose] public section

universe u

namespace DartLean

/-! # `T_100531` — an FGC ring is a UGP ring

**Citation** (`T_100531/CITE.yaml`): W. Brandal, *Commutative Rings whose Finitely Generated
Modules Decompose*, Lecture Notes in Math. 723, Springer (1979), Main Theorem 9.1 — an FGC ring
is a finite product of maximal valuation rings, almost maximal Bézout domains and torch rings
(formalized as `IsFGCRing.factor_induction`, `DartLean/Slop/Valuation/FGCStructure.lean`).
Each factor is UGP: a valuation ring is local, a domain is UGP (`T_578`), and a torch ring is UGP
(`Torch.ugp`); UGP passes to finite products and along isomorphisms.

`T_100531/LOG.yaml`: "ring is FGC ===> ring is UGP ring on the left and right".  Brandal's FGC
rings are commutative; `P_168` carries commutativity (`T_101289_15`). -/

namespace T100531

/-- UGP in mutual-divisibility form. -/
theorem ugp_iff {A : Type u} [Ring A] : P_157.left A ↔
    ∀ a b c d : A, a = c * b → b = d * a → ∃ u : A, IsUnit u ∧ a = u * b := by
  constructor
  · intro h a b c d hc hd
    refine h a b (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨r, rfl⟩; exact ⟨r * c, by rw [hc, mul_assoc]⟩
    · rintro ⟨r, rfl⟩; exact ⟨r * d, by rw [hd, mul_assoc]⟩
  · intro h a b hab
    have ha : a ∈ {x : A | ∃ r : A, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
    have hb : b ∈ {x : A | ∃ r : A, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact h a b c d hc hd

/-- A uniserial commutative ring is UGP: it is trivial or local. -/
theorem ugp_of_uniserial {A : Type u} [CommRing A] (h : P_76.left A) : P_157.left A := by
  rcases subsingleton_or_nontrivial A with hs | hs
  · exact fun a b _ => ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  · have : IsLocalRing A := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal A
      refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => ?_⟩
      rcases h M' M with hle | hle
      · exact hM'.eq_of_le hM.ne_top hle
      · exact (hM.eq_of_le hM'.ne_top hle).symm
    exact LocUGPParity.P_157_of_isLocalRing

/-- Each of Brandal's three factor types is UGP. -/
theorem ugp_of_isFGCFactor {A : Type u} [CommRing A] (h : IsFGCFactor A) : P_157.left A := by
  rcases h with hamv | ⟨hdom, -, -⟩ | htorch
  · exact ugp_of_uniserial hamv.1
  · exact T_578_left hdom
  · exact Torch.ugp htorch

/-- **Brandal 9.1 + T_100530**: a (commutative) FGC ring is UGP. -/
theorem ugp_of_isFGCRing {R : Type u} [CommRing R] (hR : IsFGCRing R) : P_157.left R := by
  refine IsFGCRing.factor_induction (motive := fun A _ => P_157.left A)
    (fun A _ hA => ugp_of_isFGCFactor hA) (fun A B _ _ hA hB => ?_)
    (fun A B _ _ e hA => P_157.well_defined e hA) hR
  rw [ugp_iff] at hA hB ⊢
  intro a b c d hc hd
  obtain ⟨u₁, hu₁, h₁⟩ := hA a.1 b.1 c.1 d.1 (congrArg Prod.fst hc) (congrArg Prod.fst hd)
  obtain ⟨u₂, hu₂, h₂⟩ := hB a.2 b.2 c.2 d.2 (congrArg Prod.snd hc) (congrArg Prod.snd hd)
  exact ⟨(u₁, u₂), Prod.isUnit_iff.2 ⟨hu₁, hu₂⟩, Prod.ext h₁ h₂⟩

end T100531

variable {R : Type u} [Ring R]

/-- **T_100531**: *FGC ⟹ UGP (both sides)*. -/
@[dart_ring_theorem]
theorem T_100531 : P_168 R → P_157.left R ∧ P_157.right R := by
  rintro ⟨hc, hfgc⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  have h : P_157.left R := T100531.ugp_of_isFGCRing hfgc
  exact ⟨h, RingProperty.right_of_isMulCommutative hc h⟩

end DartLean
