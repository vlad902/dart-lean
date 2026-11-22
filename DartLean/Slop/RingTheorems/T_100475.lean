module

public import DartLean.Slop.RingTheorems.T_100161
public import DartLean.Slop.Duo.YuQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100475` — exchange ring: right quasi-duo ⟺ left quasi-duo

**Citation** (`T_100475/CITE.yaml`): T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range
descent*, J. Pure Appl. Algebra 195 (2005), Theorem 4.6 (if `R ⧸ rad R` is exchange: `R` right
quasi-duo ⟺ quasi-duo ⟺ `R ⧸ rad R` reduced); the entry was mined from W. Chen, *On semiabelian
π-regular rings*, Int. J. Math. Math. Sci. (2007), Remark 4.1, which quotes it.

Proof: a one-sided quasi-duo ring has `R ⧸ J(R)` without nonzero square-zero elements
(`sq_eq_zero_of_quasiDuo`, on `R` or on `Rᵐᵒᵖ`, using `J(Rᵐᵒᵖ) = J(R)ᵒᵖ`).  Then `R ⧸ J(R)` and
its opposite are Abelian exchange rings, hence left quasi-duo (`T_100161`), and left quasi-duo
lifts along surjections whose kernel lies in the Jacobson radical.

**Strengthening over the entry:** `T_100475_quotient` only assumes `R ⧸ J(R)` is exchange (the
Lam–Dugas hypothesis) and adds the third equivalent condition "`R ⧸ J(R)` is reduced". -/

variable {R : Type u} [Ring R]

namespace ExchangeQD

open MulOpposite

/-- Left quasi-duo lifts along a surjection `f : R → S` with `ker f ⊆ J(R)`, from an exchange
ring `S` without nonzero square-zero elements. -/
theorem P_96_left_of_surjective_of_exchange {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ x, f x = 0 → x ∈ Ring.jacobson R) (hex : P_47 S)
    (hsq : ∀ y : S, y * y = 0 → y = 0) : P_96.left R := by
  have hS : P_96.left S := P_96_left_of_exchange_of_abelian hex (isAbelianRing_of_sq_eq_zero hsq)
  intro M hM x hx r
  have hJ : Ring.jacobson R ≤ M := Ring.jacobson_le_of_isMaximal (m := M)
  have hback : ∀ t : R, f t ∈ M.map f → t ∈ M := by
    intro t ht
    obtain ⟨m, hm, hmt⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp ht
    have : t - m ∈ Ring.jacobson R := hker _ (by rw [map_sub, hmt, sub_self])
    simpa using M.add_mem (hJ this) hm
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf hM with htop | hmax
  · exact hback _ (htop ▸ Submodule.mem_top)
  · exact hback _ (by simpa using hS _ hmax (f x) (Ideal.mem_map_of_mem f hx) (f r))

/-- If `R ⧸ J(R)` is exchange without nonzero square-zero elements, `R` is quasi-duo on both
sides. -/
theorem P_96_of_quotient (hex : P_47 (R ⧸ Ring.jacobson R))
    (hsq : ∀ y : R ⧸ Ring.jacobson R, y * y = 0 → y = 0) : P_96.left R ∧ P_96.right R := by
  refine ⟨P_96_left_of_surjective_of_exchange _ Ideal.Quotient.mk_surjective
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp hx) hex hsq, ?_⟩
  refine P_96_left_of_surjective_of_exchange (R := Rᵐᵒᵖ)
    (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)))
    (fun b => ⟨op (Ideal.Quotient.mk_surjective b.unop).choose, by
      simp [(Ideal.Quotient.mk_surjective b.unop).choose_spec]⟩) (fun x hx => ?_)
    (P_47.symmetric hex) (fun y hy => unop_injective (hsq _ (op_injective hy)))
  have : Ideal.Quotient.mk (Ring.jacobson R) x.unop = 0 := by
    simpa using congrArg unop hx
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp this)

/-- Right quasi-duo ⟹ `R ⧸ J(R)` has no nonzero square-zero elements. -/
theorem sq_eq_zero_of_P_96_right (hqd : P_96.right R) :
    ∀ y : R ⧸ Ring.jacobson R, y * y = 0 → y = 0 := by
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h := sq_eq_zero_of_quasiDuo (R := Rᵐᵒᵖ) hqd (Ideal.Quotient.mk _ (op x)) (by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← op_mul]
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hy)
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end ExchangeQD

/-- **Lam–Dugas Thm. 4.6** (form used for T_100475): if `R ⧸ J(R)` is exchange, then right quasi-duo,
left quasi-duo and "`R ⧸ J(R)` reduced" are equivalent. -/
theorem T_100475_quotient (hex : P_47 (R ⧸ Ring.jacobson R)) :
    (P_96.right R ↔ P_96.left R) ∧ (P_96.left R ↔ IsReduced (R ⧸ Ring.jacobson R)) := by
  have key : IsReduced (R ⧸ Ring.jacobson R) → P_96.left R ∧ P_96.right R := fun h =>
    ExchangeQD.P_96_of_quotient hex fun y hy => IsReduced.eq_zero y ⟨2, by rw [sq, hy]⟩
  have red : ∀ hsq : (∀ y : R ⧸ Ring.jacobson R, y * y = 0 → y = 0),
      IsReduced (R ⧸ Ring.jacobson R) := DartLean.DuoDistributive.isReduced_of_sq
  refine ⟨⟨fun h => (key (red (ExchangeQD.sq_eq_zero_of_P_96_right h))).1,
    fun h => (key (YuQD.isReduced_quotient_jacobson_of_P_96_left h)).2⟩,
    ⟨YuQD.isReduced_quotient_jacobson_of_P_96_left, fun h => (key h).1⟩⟩

/-- **T_100475**: in an exchange ring, right quasi-duo ⟺ left quasi-duo. -/
@[dart_ring_theorem]
theorem T_100475 :
    P_47 R ∧ P_96.right R ↔ P_47 R ∧ P_96.left R :=
  and_congr_right_iff.mpr fun hex => (T_100475_quotient (IsExchange.surjective hex _ Ideal.Quotient.mk_surjective)).1

end DartLean
