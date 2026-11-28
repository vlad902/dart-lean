module

public import DartLean.Slop.RingTheorems.T_101462.DirectlyFinite
public import DartLean.Slop.RingTheorems.T_101462.Decomposition
public import DartLean.Slop.Matrix.Corner

@[expose] public section

namespace DartLean.T101462

open QCTypes QuasiContIC

variable {S : Type*} [Ring S] {e : S}

/-- Gluing the Ore equations with complementary idempotents, working in the opposite
ring so that the right regular summands are Lean left modules. -/
theorem exists_ore_peirce (he : IsIdempotentElem e)
    (hd : Decomp S S (Ideal.span {e}) (Ideal.span {1 - e}))
    (hinj : Module.Injective S (Ideal.span ({1 - e} : Set S)))
    (hzero : ∀ r : S, (1 - e) * r * e = 0)
    [IsBezout he.Cornerᵐᵒᵖ] [IsDedekindFiniteMonoid he.Cornerᵐᵒᵖ]
    (hQC : P_109.right he.Cornerᵐᵒᵖ) (r s : S) (hs : s ∈ nonZeroDivisors S) :
    ∃ c k : S, c ∈ nonZeroDivisors S ∧ r * c = s * k := by
  let f := 1 - e
  have hf : IsIdempotentElem f := he.one_sub
  have hef : e * f = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hfe : f * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hsum : e + f = 1 := by rw [add_comm, sub_add_cancel]
  have split (x : S) : x * e + x * f = x := by rw [← mul_add, hsum, mul_one]
  have splitL (x : S) : e * x + f * x = x := by rw [← add_mul, hsum, one_mul]
  have hefix (x : S) : e * (x * e) = x * e := by
    have h := splitL (x * e)
    rwa [← mul_assoc f, hzero x, add_zero] at h
  let D : Ideal S := Ideal.span {e}
  let P : Ideal S := Ideal.span {f}
  have memD (x : S) : x ∈ D ↔ x * e = x := TauCeti.mem_span_singleton_iff_mul_eq_self he
  have memP (x : S) : x ∈ P ↔ x * f = x := TauCeti.mem_span_singleton_iff_mul_eq_self hf
  have hfmem : f ∈ P := (memP _).mpr hf.eq
  have hemem : e ∈ D := (memD _).mpr he.eq
  let b := s * e
  let a := f * s * f
  let m := e * s * f
  have hbE : b * e = b := by dsimp [b]; rw [mul_assoc, he.eq]
  have hEb : e * b = b := hefix s
  have hFa : f * a = a := by dsimp [a]; rw [← mul_assoc, ← mul_assoc, hf.eq]
  have haF : a * f = a := by dsimp [a]; rw [mul_assoc _ f f, hf.eq]
  have hEm : e * m = m := by dsimp [m]; rw [← mul_assoc, ← mul_assoc, he.eq]
  have hmF : m * f = m := by dsimp [m]; rw [mul_assoc _ f f, hf.eq]
  have hfs : f * s = a := by
    have h := split (f * s)
    rw [hzero s, zero_add] at h
    exact h.symm
  have hsf : s * f = a + m := by rw [← add_mul, add_comm (f * s), splitL]
  have hs' : s = b + (a + m) := by rw [← hsf, split]
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp hs
  let A := mulBetween (A := P) (B := P) a
    (fun x _ => (memP _).mpr (by rw [mul_assoc, haF]))
  let _ : Module.Injective S P := hinj
  have hA : Function.Injective A := LinearMap.ker_eq_bot.mp (by
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot S).mpr
    apply Subtype.ext
    apply hsL
    have hv := (memP x.val).mp x.property
    have hxa : x.val * a = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    calc x.val * s = x.val * a := by conv_lhs => rw [← hv, mul_assoc, hfs]
      _ = 0 := hxa)
  obtain ⟨G, hG⟩ := Module.Injective.extension_property S P P P A hA LinearMap.id
  let l := (G ⟨f, hfmem⟩).val
  have hlF : l * f = l := (memP _).mp (G ⟨f, hfmem⟩).property
  have hFl : f * l = l := congrArg Subtype.val (G.map_smul f ⟨f, hfmem⟩).symm |>.trans
    (congrArg (fun x : P => (G x).val) (Subtype.ext hf.eq))
  have hal : a * l = f := by
    have h := DFunLike.congr_fun hG (⟨f, hfmem⟩ : P)
    have hAf : A ⟨f, hfmem⟩ = a • (⟨f, hfmem⟩ : P) := Subtype.ext (hFa.trans haF.symm)
    change G (A ⟨f, hfmem⟩) = ⟨f, hfmem⟩ at h
    rw [hAf, map_smul] at h
    exact congrArg Subtype.val h
  have hbL (z : S) (hzE : z * e = z) (hz : z * b = 0) : z = 0 := by
    let p := f - l * a
    have hpF : p * f = p := by dsimp [p]; rw [sub_mul, hf.eq, mul_assoc, haF]
    let M := mulBetween (A := D) (B := P) (m * p)
      (fun x _ => (memP _).mpr (by rw [mul_assoc, mul_assoc, hpF]))
    let B := mulBetween (A := D) (B := D) b
      (fun x _ => (memD _).mpr (by rw [mul_assoc, hbE]))
    have hker : LinearMap.ker M ⊓ LinearMap.ker B = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx, hxb⟩
      have hx : x.val * (m * p) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      have hxb : x.val * b = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hxb)
      have hxm : x.val * m = x.val * m * l * a := by
        rw [← mul_assoc] at hx
        change x.val * m * (f - l * a) = 0 at hx
        rwa [mul_sub, mul_assoc _ m f, hmF, ← mul_assoc _ l a, sub_eq_zero] at hx
      have hxF : x.val * f = 0 := by
        rw [← (memD _).mp x.property, mul_assoc, hef, mul_zero]
      have hxlF : (x.val * m * l) * f = x.val * m * l := by rw [mul_assoc, hlF]
      have hxA : x.val * a = 0 := by rw [← hfs, ← mul_assoc, hxF, zero_mul]
      have hxlS : x.val * m * l * s = x.val * m * l * a := by
        conv_lhs => rw [← hxlF, mul_assoc, hfs]
      have hxzero : x.val = x.val * m * l := sub_eq_zero.mp (hsL _ (by
        rw [sub_mul, hxlS, ← hxm]
        conv_lhs => rw [hs', mul_add, mul_add, hxb, hxA, zero_add, zero_add, sub_self]))
      have := congrArg (· * f) hxzero
      rw [hxF, hxlF] at this
      exact (Submodule.mem_bot S).mpr (Subtype.ext (hxzero.trans this.symm))
    have hbot : LinearMap.ker B = ⊥ := by
      by_contra hne
      exact essential_ker_of_orth hd.orth M _ hne hker
    have hz' : (⟨z, (memD _).mpr hzE⟩ : D) ∈ LinearMap.ker B := Subtype.ext hz
    rw [hbot, Submodule.mem_bot] at hz'
    exact congrArg Subtype.val hz'
  let bc : he.Corner := ⟨b, (Subsemigroup.mem_corner_iff he).mpr ⟨hEb, hbE⟩⟩
  have hbreg : MulOpposite.op bc ∈ nonZeroDivisors he.Cornerᵐᵒᵖ := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz => MulOpposite.unop_injective (Subtype.ext ?_),
      fun z hz => MulOpposite.unop_injective (Subtype.ext ?_)⟩
    · exact hbL _ ((Subsemigroup.mem_corner_iff he).mp z.unop.property).2
        (congrArg (fun x : he.Cornerᵐᵒᵖ => x.unop.val) hz)
    · apply hsR
      have hz' : b * z.unop.val = 0 := congrArg (fun x : he.Cornerᵐᵒᵖ => x.unop.val) hz
      rwa [← ((Subsemigroup.mem_corner_iff he).mp z.unop.property).1, ← mul_assoc]
  have divide (q : S) (heq : e * q = q) (hqf : q * f = q) :
      ∃ w : S, e * w = w ∧ w * f = w ∧ b * w = q := by
    let B := mulBetween (A := D) (B := D) b
      (fun x _ => (memD _).mpr (by rw [mul_assoc, hbE]))
    have hB : Function.Injective B := LinearMap.ker_eq_bot.mp (by
      rw [eq_bot_iff]
      intro z hz
      exact (Submodule.mem_bot S).mpr (Subtype.ext (hbL _ ((memD _).mp z.property)
        (congrArg Subtype.val (LinearMap.mem_ker.mp hz)))))
    let Q := mulBetween (A := D) (B := P) q
      (fun x _ => (memP _).mpr (by rw [mul_assoc, hqf]))
    obtain ⟨G, hG⟩ := Module.Injective.extension_property S P D D B hB Q
    let w := (G ⟨e, hemem⟩).val
    have hew : e * w = w := congrArg Subtype.val (G.map_smul e ⟨e, hemem⟩).symm |>.trans
      (congrArg (fun x : D => (G x).val) (Subtype.ext he.eq))
    have h := DFunLike.congr_fun hG (⟨e, hemem⟩ : D)
    change G (B ⟨e, hemem⟩) = Q ⟨e, hemem⟩ at h
    have hBe : B ⟨e, hemem⟩ = b • (⟨e, hemem⟩ : D) := Subtype.ext (hEb.trans hbE.symm)
    rw [hBe, map_smul] at h
    exact ⟨w, hew, (memP _).mp (G ⟨e, hemem⟩).property,
      (congrArg Subtype.val h).trans heq⟩
  let bot (x : he.Cornerᵐᵒᵖ) : S := x.unop.val
  have botL (x : he.Cornerᵐᵒᵖ) : e * bot x = bot x :=
    ((Subsemigroup.mem_corner_iff he).mp x.unop.property).1
  have botR (x : he.Cornerᵐᵒᵖ) : bot x * e = bot x :=
    ((Subsemigroup.mem_corner_iff he).mp x.unop.property).2
  let yc : he.Corner := Corner.proj he r
  have hyc : yc.val = r * e := by change e * r * e = _; rw [mul_assoc, hefix]
  obtain ⟨d, x, t, c, k, _, _, hx, ht, _, hrow, hc, i, j, hij⟩ :=
    BezoutQCOre.exists_ore_rows hQC (MulOpposite.op yc) (MulOpposite.op bc) hbreg
  have hdx : bot d * bot x = r * e := (congrArg bot hx).trans hyc
  have hdt : bot d * bot t = b := congrArg bot ht
  have hcx : bot x * bot c + bot t * bot k = 0 := congrArg bot hrow
  have hci : bot i * bot c + bot j * bot k = e := congrArg bot hij
  have hbOff (z : S) (hz : e * z = z) (hbz : b * z = 0) : z = 0 := by
    apply hsR
    rwa [← hz, ← mul_assoc]
  have htOff (z : S) (hz : e * z = z) (htz : bot t * z = 0) : z = 0 :=
    hbOff z hz (by rw [← hdt, mul_assoc, htz, mul_zero])
  have hcOff (z : S) (hz : e * z = z) (hcz : bot c * z = 0) : z = 0 := by
    have hkz : bot k * z = 0 := htOff _ (by rw [← mul_assoc, botL])
      (by
        have h := congrArg (· * z) hcx
        rwa [add_mul, mul_assoc, hcz, mul_zero, zero_add, zero_mul, mul_assoc] at h)
    have h := congrArg (· * z) hci
    rwa [add_mul, mul_assoc, hcz, mul_zero, zero_add, mul_assoc, hkz, mul_zero, hz, eq_comm] at h
  let u := f * r * f
  let v := e * r * f
  have hrF : r * f = u + v := by rw [← add_mul, add_comm (f * r), splitL]
  have huF : u * f = u := by dsimp [u]; rw [mul_assoc _ f f, hf.eq]
  have hFu : f * u = u := by dsimp [u]; rw [← mul_assoc, ← mul_assoc, hf.eq]
  have hvF : v * f = v := by dsimp [v]; rw [mul_assoc _ f f, hf.eq]
  have hEv : e * v = v := by dsimp [v]; rw [← mul_assoc, ← mul_assoc, he.eq]
  have hsl : s * l = f + m * l := by
    conv_lhs => rw [← hFl, ← mul_assoc, hsf, add_mul, hal]
  obtain ⟨w, hEw, _, hbw⟩ := divide (v - m * (l * u))
    (by rw [mul_sub, hEv, ← mul_assoc, hEm])
    (by rw [sub_mul, hvF, mul_assoc m, mul_assoc l, huF])
  have hyprod : (r * e) * bot c = -(b * bot k) := by
    rw [eq_neg_iff_add_eq_zero, ← hdx, ← hdt, mul_assoc, mul_assoc, ← mul_add, hcx, mul_zero]
  refine ⟨f + bot c, l * u + w - bot k, mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    rw [add_mul] at hz
    have hcz : bot c * z = 0 := by
      have h := congrArg (e * ·) hz
      rwa [mul_add, ← mul_assoc, hef, zero_mul, zero_add, ← mul_assoc, botL, mul_zero] at h
    have hfz : f * z = 0 := by simpa only [hcz, add_zero] using hz
    exact hcOff _ (by simpa only [hfz, add_zero] using splitL z) hcz
  · intro z hz
    rw [mul_add] at hz
    have hzc : z * bot c = 0 := by
      have h := congrArg (· * e) hz
      rwa [add_mul, mul_assoc, hfe, mul_zero, zero_add, mul_assoc, botR, zero_mul] at h
    have hzF : z * f = 0 := by simpa only [hzc, add_zero] using hz
    have hzE : z * e = z := by simpa only [hzF, add_zero] using split z
    have hEz : e * z = z := by simpa only [hzE] using hefix z
    let zc : he.Corner := ⟨z, (Subsemigroup.mem_corner_iff he).mpr ⟨hEz, hzE⟩⟩
    have hz' := (mem_nonZeroDivisors_iff.mp hc).1 (MulOpposite.op zc)
      (MulOpposite.unop_injective (Subtype.ext hzc))
    exact congrArg bot hz'
  · have hrC : r * bot c = (r * e) * bot c := by rw [mul_assoc, botL]
    have hsK : s * bot k = b * bot k := by rw [mul_assoc, botL]
    have hsW : s * w = b * w := by rw [mul_assoc, hEw]
    rw [mul_add, hrF, hrC, hyprod, mul_sub, mul_add, ← mul_assoc s, hsl,
      add_mul, hFu, mul_assoc m, hsW, hbw, hsK]
    abel

end DartLean.T101462
