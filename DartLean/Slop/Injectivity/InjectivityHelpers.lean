module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_170.Def


@[expose] public section

universe u

namespace DartLean

/-! # Injectivity helpers

Left-handed engines for T_100593 and T_100594; the right-handed versions are obtained at `Rᵐᵒᵖ`.

* `injective_of_forall_fg_extends_of_P_170_right`: if every map from a **finitely generated** left
  ideal to `R` extends (left F-injectivity) and `R_R` is linearly compact, then `R` is left
  self-injective.  `P_80_left_of_P_108_left_of_P_170_right` specializes it to FI-injectivity.
* `P_106_left_of_P_104_left_of_P_7`: left distributive ∧ Baer ⟹ left Ikeda–Nakayama.
-/

namespace InjectivityHelpers

variable {R : Type u} [Ring R]

open MulOpposite IdealHomExtension

/-! ### T_100593: F-injectivity and right linear compactness -/

/-- **Left F-injective ∧ right linearly compact ⟹ left self-injective.**

Let `g : I → R` be left linear.  For each finitely generated left ideal `T ≤ I`, `g|_T` is right
multiplication by some `c_T`, and the set of such elements is the coset `c_T + r(T)` of the right
ideal `r(T)`.  These cosets are finitely solvable (`T₁ + ⋯ + Tₙ` is again finitely generated), so
linear compactness of `R_R` gives a common `c`; since every `x ∈ I` lies in the finitely generated
`Rx`, `g = (· * c)` on `I`, and Baer's criterion applies. -/
theorem injective_of_forall_fg_extends_of_P_170_right
    (hF : ∀ T : Ideal R, T.FG → ∀ f : T →ₗ[R] R, Extends f) (hlc : P_170.right R) :
    P_80.left R := by
  classical
  refine Module.Baer.injective fun I g => ?_
  let ι := {T : Ideal R // T ≤ I ∧ T.FG}
  have hc : ∀ T : ι, ∃ c : R, ∀ (x : R) (hx : x ∈ T.val), g ⟨x, T.property.1 hx⟩ = x * c := fun T =>
    (FIInjective.extends_iff_exists_mul (g.comp (Submodule.inclusion T.property.1))).mp
      (hF _ T.property.2 _)
  choose c hc using hc
  obtain ⟨y, hy⟩ := hlc ι (fun T => leftAnnihilator (op '' (T.val : Set R))) (fun T => op (c T))
    (by
      intro s
      let T : ι := ⟨s.sup (fun i : ι => i.val), Finset.sup_le fun i _ => i.property.1,
        Submodule.fg_finset_sup _ _ fun i _ => i.property.2⟩
      refine ⟨op (c T), fun i hi => ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hc T t (Finset.le_sup (f := fun i : ι => i.val) hi ht)
      have h2 := hc i t ht
      rw [← op_sub, ← op_mul, op_eq_zero_iff, mul_sub, ← h1, ← h2, sub_self])
  refine ⟨LinearMap.toSpanSingleton R R y.unop, fun x hx => ?_⟩
  have hxT : x ∈ Ideal.span ({x} : Set R) := Ideal.mem_span_singleton_self x
  let T : ι := ⟨Ideal.span {x}, (Ideal.span_singleton_le_iff_mem _).mpr hx,
    ⟨{x}, by simp⟩⟩
  have h := hy T (op x) ⟨x, hxT, rfl⟩
  have h' : x * (y.unop - c T) = 0 := by
    have := congrArg unop h
    simpa using this
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, hc T x hxT]
  rw [mul_sub, sub_eq_zero] at h'
  exact h'

/-- **T_100593 core.**  Left FI-injective ∧ right linearly compact ⟹ left self-injective (only the
consequence "maps from finitely generated left ideals extend" of FI-injectivity is used). -/
theorem P_80_left_of_P_108_left_of_P_170_right (hfi : P_108.left R) (hlc : P_170.right R) :
    P_80.left R :=
  injective_of_forall_fg_extends_of_P_170_right
    (fun T hT f => hfi T f (by
      rw [LinearMap.range_eq_map]; exact ((Submodule.fg_top _).mpr hT).map f))
    hlc

/-! ### T_100594: left distributive Baer rings are left Ikeda–Nakayama -/

open DistributiveHelpers

/-- A left distributive Baer ring is reduced. -/
theorem eq_zero_of_mul_self_of_P_104_left_of_P_7 (hd : P_104.left R) (h7 : P_7 R) {x : R}
    (hx : x * x = 0) : x = 0 :=
  eq_zero_of_mul_self_of_P_72_left hd
    (P_72_left_iff_exists_isIdempotentElem.mpr fun x =>
      P_7_left_iff_exists_isIdempotentElem.mp h7 {x}) hx

/-- In a reduced left distributive ring, `Ru ∩ Rv = 0 ⟹ uv = 0`: Tuganbaev 5.13(1) gives `t`
with `tu = 0` and `(1 - t)v = 0`; reducedness turns `tu = 0` into `ut = 0`, so `uv = utv = 0`. -/
theorem mul_eq_zero_of_disjoint (hd : P_104.left R) (hred : ∀ x : R, x * x = 0 → x = 0)
    {u v : R} (h : Disjoint (Ideal.span {u} : Ideal R) (Ideal.span {v})) : u * v = 0 := by
  obtain ⟨t, htu, htv⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd h
  have hut : u * t = 0 := mul_eq_zero_comm_of_mul_self hred htu
  have hv : v = t * v := by
    rw [sub_mul, one_mul, sub_eq_zero] at htv; exact htv
  rw [hv, ← mul_assoc, hut, zero_mul]

/-- **T_100594 core.  Left distributive ∧ Baer ⟹ left Ikeda–Nakayama.**

The ring is reduced and its idempotents are central.  Write `l(B) = Rp`, `l(C) = Rq`,
`l(B ∩ C) = Rs` (Baer).  If `(B ∩ C) a = 0` then `a ∈ l(B ∩ C)` (reduced), so `a = as`.  Put
`h = (1-p)(1-q)s`, a central idempotent.  For `y ∈ B`, `z ∈ C` the left ideals `R hy ⊆ B` and
`R hz ⊆ C` meet inside `B ∩ C ∩ Rs`, which is `0` because `s` kills `B ∩ C`; so `hyz = hy·hz = 0`.
Thus `hy ∈ l(C) = Rq`, so `hy = qhy = 0`; thus `h ∈ l(B) = Rp`, so `h = ph = 0`.  Finally
`a = pa + q(1-p)a + (1-p)(1-q)a` with `B·pa = 0`, `C·q(1-p)a = 0` and `(1-p)(1-q)a = ha = 0`. -/
theorem P_106_left_of_P_104_left_of_P_7 (hd : P_104.left R) (h7 : P_7 R) : P_106.left R := by
  have hred : ∀ x : R, x * x = 0 → x = 0 := fun _ hx =>
    eq_zero_of_mul_self_of_P_104_left_of_P_7 hd h7 hx
  have hrev : ∀ {a b : R}, a * b = 0 → b * a = 0 := fun h => mul_eq_zero_comm_of_mul_self hred h
  have hBaer := P_7_left_iff_exists_isIdempotentElem.mp h7
  have hfix : ∀ {g z : R}, IsIdempotentElem g → z ∈ Ideal.span ({g} : Set R) → z * g = z := by
    intro g z hg hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, hg.eq]
  intro B C a
  constructor
  · intro ha
    obtain ⟨p, hp, hpB⟩ := hBaer (B : Set R)
    obtain ⟨q, hq, hqC⟩ := hBaer (C : Set R)
    obtain ⟨s, hs, hsBC⟩ := hBaer ((B ⊓ C : Ideal R) : Set R)
    have hpc : ∀ z, Commute p z := idem_comm hd hp
    have hqc : ∀ z, Commute q z := idem_comm hd hq
    have hsc : ∀ z, Commute s z := idem_comm hd hs
    have hpB' : ∀ y ∈ B, p * y = 0 := by
      have : p ∈ leftAnnihilator (B : Set R) := hpB ▸ Ideal.mem_span_singleton_self p
      exact fun y hy => this y hy
    have hqC' : ∀ y ∈ C, q * y = 0 := by
      have : q ∈ leftAnnihilator (C : Set R) := hqC ▸ Ideal.mem_span_singleton_self q
      exact fun y hy => this y hy
    have hsBC' : ∀ y ∈ B ⊓ C, s * y = 0 := by
      have : s ∈ leftAnnihilator ((B ⊓ C : Ideal R) : Set R) :=
        hsBC ▸ Ideal.mem_span_singleton_self s
      exact fun y hy => this y hy
    have has : a * s = a := by
      have : a ∈ leftAnnihilator ((B ⊓ C : Ideal R) : Set R) := fun y hy => hrev (ha y hy)
      rw [hsBC] at this
      exact hfix hs this
    set h := (1 - p) * (1 - q) * s with hh
    have hhc : ∀ z, Commute h z := fun z =>
      (((Commute.one_left z).sub_left (hpc z)).mul_left
        ((Commute.one_left z).sub_left (hqc z))).mul_left (hsc z)
    have hhid : IsIdempotentElem h :=
      (IsIdempotentElem.mul_of_commute ((Commute.one_left (1 - q)).sub_left (hpc (1 - q)))
        hp.one_sub hq.one_sub).mul_of_commute (hsc _).symm hs
    have hsh : s * h = h := by
      rw [(hsc h).eq, hh, mul_assoc, hs.eq]
    have hph : p * h = 0 := by
      have hp0 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
      rw [hh, ← mul_assoc, ← mul_assoc, hp0, zero_mul, zero_mul]
    have hqh : q * h = 0 := by
      have hq0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.eq, sub_self]
      rw [hh, ← mul_assoc, ← mul_assoc, (hqc (1 - p)).eq, mul_assoc (1 - p) q, hq0, mul_zero,
        zero_mul]
    -- `h y z = 0` for `y ∈ B`, `z ∈ C`
    have hyz : ∀ y ∈ B, ∀ z ∈ C, h * y * z = 0 := by
      intro y hy z hz
      have hdisj : Disjoint (Ideal.span {h * y} : Ideal R) (Ideal.span {h * z}) := by
        rw [Submodule.disjoint_def]
        intro w hw1 hw2
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw1
        have hwB : r * (h * y) ∈ B := B.mul_mem_left _ (B.mul_mem_left _ hy)
        have hwC : r * (h * y) ∈ C := by
          obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hw2
          rw [← hr']; exact C.mul_mem_left _ (C.mul_mem_left _ hz)
        have h0 := hsBC' _ (Submodule.mem_inf.mpr ⟨hwB, hwC⟩)
        calc r * (h * y) = r * (s * h * y) := by rw [hsh]
          _ = s * (r * (h * y)) := by
              rw [← mul_assoc s r, (hsc r).eq, mul_assoc r s, mul_assoc s h y]
          _ = 0 := h0
      have := mul_eq_zero_of_disjoint hd hred hdisj
      calc h * y * z = h * y * (h * z) := by
            rw [← mul_assoc, mul_assoc h y h, ← (hhc y).eq, ← mul_assoc, hhid.eq]
        _ = 0 := this
    have hy0 : ∀ y ∈ B, h * y = 0 := by
      intro y hy
      have hmem : h * y ∈ leftAnnihilator (C : Set R) := fun z hz => hyz y hy z hz
      rw [hqC] at hmem
      rw [← hfix hq hmem, ← (hqc _).eq, ← mul_assoc, hqh, zero_mul]
    have hh0 : h = 0 := by
      have hmem : h ∈ leftAnnihilator (B : Set R) := fun y hy => hy0 y hy
      rw [hpB] at hmem
      rw [← hfix hp hmem, ← (hpc h).eq, hph]
    have hpq : p * q = q * p := (hpc q).eq
    have e : (1 - p) * (1 - q) * a = 0 :=
      calc (1 - p) * (1 - q) * a = (1 - p) * (1 - q) * (s * a) := by rw [(hsc a).eq, has]
        _ = h * a := by rw [hh, mul_assoc ((1 - p) * (1 - q))]
        _ = 0 := by rw [hh0, zero_mul]
    refine ⟨p * a, q * ((1 - p) * a), fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [← mul_assoc, ← (hpc y).eq, hpB' y hy, zero_mul]
    · rw [← mul_assoc, ← (hqc y).eq, hqC' y hy, zero_mul]
    · have key : a - (p * a + q * ((1 - p) * a)) = (1 - p) * (1 - q) * a + (q * p - p * q) * a := by
        noncomm_ring
      rw [e, hpq, sub_self, zero_mul, add_zero, sub_eq_zero] at key
      exact key
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

end InjectivityHelpers

end DartLean
