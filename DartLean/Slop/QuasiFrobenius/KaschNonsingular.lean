module

public import DartLean.Slop.QuasiFrobenius.Kasch
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

/-! # Kasch rings: nonsingular ⟹ semisimple, Rickart ⟹ semisimple, DCC⊥ ⟹ semilocal

Left-handed cores of `T_100103`, `T_100115` and `T_100116`.

* `exists_ne_zero_mul_eq_zero_of_kasch`: in a left Kasch ring every maximal left ideal `T` kills a
  nonzero element on the left: `T y = 0`, `y ≠ 0` (so `T = l(y)`).
* `isSemisimpleRing_of_forall_isEssential`: a ring with no proper essential left ideal is
  semisimple (complements are summands).
* `isSemisimpleRing_of_kasch_of_nonsingular` (Stenström, *Rings of Quotients*, XI §5 Ex. 2):
  left Kasch + left nonsingular ⟹ semisimple.  A proper essential left ideal lies in a maximal
  `T = l(y)`, making `l(y)` essential and `y ∈ Z_l = 0`.
* `isVonNeumannRegular_of_kasch_of_rightRickart` (Nicholson–Yousif, Example 7.38(9)): left Kasch +
  right Rickart ⟹ von Neumann regular, via N&Y Prop. 1.46 (`exists_mul_eq_of_kasch`); then
  regular ⟹ left Rickart ⟹ left nonsingular.
* `isArtinianRing_quotient_jacobson_of_kasch_of_dcc` (Stenström XI Ex. 16(ii)): left Kasch + DCC on
  left annihilators ⟹ `R ⧸ J` Artinian; `J = l(a₁, …, aₙ)` with each `l(aᵢ)` maximal, so
  `R ⧸ J ↪ ∏ R ⧸ l(aᵢ)`, a finite product of simple modules.
-/

universe u

namespace DartLean

namespace KaschNonsingular

variable {R : Type u} [Ring R]

/-- **Left Kasch: a maximal left ideal is a left annihilator.** -/
theorem exists_ne_zero_mul_eq_zero_of_kasch (hk : P_81.left R) {T : Ideal R}
    (hT : T.IsMaximal) : ∃ y : R, y ≠ 0 ∧ ∀ t ∈ T, t * y = 0 := by
  have hsimple : IsSimpleModule R (R ⧸ T) := isSimpleModule_iff_isCoatom.mpr hT.out
  obtain ⟨I, _, ⟨g⟩⟩ := hk (R ⧸ T) hsimple
  have hg : ∀ r : R, ((g (Submodule.Quotient.mk r) : I) : R) =
      r * ((g (Submodule.Quotient.mk 1) : I) : R) := by
    intro r
    have hmk : (Submodule.Quotient.mk r : R ⧸ T) = r • (Submodule.Quotient.mk 1 : R ⧸ T) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, map_smul, Submodule.coe_smul, smul_eq_mul]
  refine ⟨((g (Submodule.Quotient.mk 1) : I) : R), fun h0 => ?_, fun t ht => ?_⟩
  · have h1 : g (Submodule.Quotient.mk 1) = 0 := Subtype.ext h0
    rw [map_eq_zero_iff g g.injective, Submodule.Quotient.mk_eq_zero] at h1
    exact hT.ne_top ((Ideal.eq_top_iff_one T).mpr h1)
  · rw [← hg t, (Submodule.Quotient.mk_eq_zero T).mpr ht, map_zero, ZeroMemClass.coe_zero]

/-- A ring in which the only essential left ideal is `R` itself is semisimple. -/
theorem isSemisimpleRing_of_forall_isEssential (h : ∀ L : Ideal R, IsEssential L → L = ⊤) :
    IsSemisimpleRing R := by
  refine { exists_isCompl := fun L => ?_ }
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  exact ⟨C, hdisj, codisjoint_iff.mpr (h _ hess)⟩

/-- **Stenström, *Rings of Quotients*, Chap. XI §5 Example 2** (left-handed): a left nonsingular,
left Kasch ring is semisimple. -/
theorem isSemisimpleRing_of_kasch_of_nonsingular (hk : P_81.left R)
    (hns : P_73.left R) : IsSemisimpleRing R := by
  refine isSemisimpleRing_of_forall_isEssential fun L hL => ?_
  by_contra hne
  obtain ⟨T, hT, hLT⟩ := Ideal.exists_le_maximal L hne
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mul_eq_zero_of_kasch hk hT
  refine hy0 (hns y (IsEssential.mono (fun t ht => ?_) hL))
  rw [mem_leftAnnihilator_singleton]
  exact hy t (hLT ht)

/-- **Nicholson–Yousif, Example 7.38(9)**: a left Kasch, right Rickart ring is von Neumann
regular.  If `r(a) = e R` then `f = 1 - e` has `a f = a` and `r(a) ⊆ r(f)`, so N&Y Prop. 1.46
(`exists_mul_eq_of_kasch`) gives `b a = f` and `a = a b a`. -/
theorem exists_mul_mul_eq_of_kasch_of_rightRickart (hk : P_81.left R)
    (hr : P_72.right R) (a : R) : ∃ b : R, a * b * a = a := by
  obtain ⟨e, he, hspan⟩ := (P_72_left_iff_exists_isIdempotentElem (R := Rᵐᵒᵖ)).mp hr
    (MulOpposite.op a)
  -- `r(a) = e' R` with `e' = unop e`.
  have hmem : ∀ x : R, a * x = 0 ↔ ∃ c : R, (MulOpposite.unop e) * c = x := by
    intro x
    have := SetLike.ext_iff.mp hspan (MulOpposite.op x)
    rw [mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff,
      mem_span_singleton_iff] at this
    rw [this]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c.unop, by simpa using congrArg MulOpposite.unop hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨MulOpposite.op c, by rw [← hc]; rfl⟩
  set e' : R := MulOpposite.unop e with he'
  have he'i : IsIdempotentElem e' := by
    change e' * e' = e'
    rw [he', ← MulOpposite.unop_mul, he.eq]
  have hae : a * e' = 0 := (hmem e').mpr ⟨e', he'i.eq⟩
  have hf : IsIdempotentElem (1 - e') := he'i.one_sub
  have haf : a * (1 - e') = a := by rw [mul_sub, mul_one, hae, sub_zero]
  have hann : ∀ x : R, a * x = 0 → (1 - e') * x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := (hmem x).mp hx
    rw [← mul_assoc, sub_mul, one_mul, he'i.eq, sub_self, zero_mul]
  obtain ⟨b, hb⟩ := exists_mul_eq_of_kasch hk hf haf hann
  exact ⟨b, by rw [mul_assoc, hb, haf]⟩

/-- A von Neumann regular ring (elementwise) is left Rickart: `l(x) = R (1 - x b)`. -/
theorem P_72_left_of_regular (hreg : ∀ a : R, ∃ b : R, a * b * a = a) : P_72.left R := by
  refine P_72_left_iff_exists_isIdempotentElem.mpr fun x => ?_
  obtain ⟨b, hb⟩ := hreg x
  have hg : IsIdempotentElem (x * b) := by
    change x * b * (x * b) = x * b
    rw [← mul_assoc, hb]
  refine ⟨1 - x * b, hg.one_sub, ?_⟩
  ext y
  rw [mem_leftAnnihilator_singleton, mem_span_singleton_iff]
  constructor
  · intro hy
    exact ⟨y, by rw [mul_sub, mul_one, ← mul_assoc, hy, zero_mul, sub_zero]⟩
  · rintro ⟨c, rfl⟩
    rw [mul_assoc, sub_mul, one_mul, hb, sub_self, mul_zero]

/-- A von Neumann regular ring (elementwise) is left nonsingular. -/
theorem P_73_left_of_regular (hreg : ∀ a : R, ∃ b : R, a * b * a = a) : P_73.left R := by
  intro x hx
  obtain ⟨b, hb⟩ := hreg x
  -- `l(x) = R (1 - x b)` meets `R (x b)` trivially, and `R (x b) ∋ x b` with `x b x = x`.
  by_contra hx0
  have hxb0 : x * b ≠ 0 := fun h => hx0 (by rw [← hb, h, zero_mul])
  refine hx (Ideal.span {x * b}) (span_singleton_ne_bot hxb0) (le_bot_iff.mp fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := hz
  rw [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hz1
  obtain ⟨c, rfl⟩ := mem_span_singleton_iff.mp hz2
  rw [mul_assoc, hb] at hz1
  rw [Submodule.mem_bot, ← mul_assoc, hz1, zero_mul]

/-- **Nicholson–Yousif, Example 7.38(9)**: a left Kasch, right Rickart ring is semisimple. -/
theorem isSemisimpleRing_of_kasch_of_rightRickart (hk : P_81.left R)
    (hr : P_72.right R) : IsSemisimpleRing R :=
  isSemisimpleRing_of_kasch_of_nonsingular hk
    (P_73_left_of_regular (exists_mul_mul_eq_of_kasch_of_rightRickart hk hr))

/-- **Stenström, *Rings of Quotients*, Chap. XI Exercise 16(ii)** (left-handed): a left Kasch ring
with DCC on left annihilators is semilocal. -/
theorem isArtinianRing_quotient_jacobson_of_kasch_of_dcc (hk : P_81.left R)
    (hd : P_90.left R) : IsArtinianRing (R ⧸ Ring.jacobson R) := by
  classical
  have hwf := wellFoundedLT_leftAnnSets hd
  let ann : ∀ {n : ℕ}, (Fin n → R) → LeftAnnSets R := fun {n} a =>
    ⟨{x | ∀ i, x * a i = 0}, Set.range a, by ext x; simp⟩
  let T : Set (LeftAnnSets R) :=
    {J | ∃ (n : ℕ) (a : Fin n → R), (∀ i, (leftAnnihilator {a i}).IsMaximal) ∧ J = ann a}
  obtain ⟨J, ⟨n, a, hmax, rfl⟩, hmin⟩ :=
    hwf.has_min T ⟨ann (Fin.elim0 : Fin 0 → R), 0, Fin.elim0, fun i => i.elim0, rfl⟩
  -- `J(R) = l(a₁, …, aₙ)`.
  have hJ : ∀ x : R, x ∈ Ring.jacobson R ↔ ∀ i, x * a i = 0 := by
    intro x
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    constructor
    · intro hx i
      exact mem_leftAnnihilator_singleton.mp (hx _ (hmax i))
    · intro hx M hM
      obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mul_eq_zero_of_kasch hk hM
      have hMy : leftAnnihilator {y} = M := by
        refine (hM.eq_of_le ?_ fun t ht => ?_).symm
        · intro htop
          have h1 : (1 : R) ∈ leftAnnihilator {y} := htop ▸ Submodule.mem_top
          exact hy0 (by simpa using h1)
        · exact mem_leftAnnihilator_singleton.mpr (hy t ht)
      have hle : ann (Fin.cons y a) ≤ ann a := fun z hz i => by simpa using hz i.succ
      have heq := eq_of_le_of_not_lt hle (hmin _ ⟨n + 1, Fin.cons y a,
        fun i => Fin.cases (by rw [Fin.cons_zero, hMy]; exact hM) (fun j => by rw [Fin.cons_succ]; exact hmax j) i, rfl⟩)
      have hx' : x ∈ (ann (Fin.cons y a) : Set R) := by rw [heq]; exact hx
      rw [← hMy, mem_leftAnnihilator_singleton]
      simpa using hx' 0
  -- `R ⧸ J(R)` embeds in `∏ R ⧸ l(aᵢ)`.
  let φ : R →ₗ[R] (∀ i : Fin n, R ⧸ leftAnnihilator ({a i} : Set R)) :=
    LinearMap.pi fun i => Submodule.mkQ _
  have hker : LinearMap.ker φ = Ring.jacobson R := by
    ext x
    rw [hJ, LinearMap.mem_ker]
    simp only [φ, funext_iff, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, mem_leftAnnihilator_singleton]
  have hart : ∀ i, IsArtinian R (R ⧸ leftAnnihilator ({a i} : Set R)) := fun i => by
    have : IsSimpleModule R (R ⧸ leftAnnihilator ({a i} : Set R)) :=
      isSimpleModule_iff_isCoatom.mpr (hmax i).out
    infer_instance
  have : IsArtinian R (R ⧸ LinearMap.ker φ) :=
    isArtinian_of_linearEquiv (φ.quotKerEquivRange).symm
  rw [hker] at this
  exact isArtinian_of_tower R this

end KaschNonsingular

end DartLean
