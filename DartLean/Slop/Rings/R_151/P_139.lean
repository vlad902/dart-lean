module

public import DartLean.Slop.Products.UltraproductPIDUniversallyJapanese
public import DartLean.Slop.Rings.R_151.Ultra
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_139.Meta

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # `𝔸_ℚ` is universally Japanese

`𝔸_ℚ = 𝔸_∞ × 𝔸_f`.  `𝔸_∞` is a finite product of fields.  For `𝔸_f`: a prime `Q` pulls back to a
prime of `∏_v 𝒪_v` (integral adeles), which contains the nil-germ of an ultrafilter `𝒰` on the
finite places, so `Q` contains every finite adele vanishing `𝒰`-a.e.  If `𝒰` is principal at `v`,
the kernel of `x ↦ x_v` lies in `Q` and `𝔸_f / ker ≅ ℚ_v` is a field.  Otherwise the truncation
`ψ_𝒰 : 𝔸_f ↠ ∏_𝒰 𝒪_v` has kernel inside `Q`, and `∏_𝒰 𝒪_v` is universally Japanese
(`UltraN2.P_139_UP`, the `𝒪_v` being characteristic-zero DVRs). -/

namespace R_151

open R_151 R_151 UPi

instance (v : Pl) : CharZero (v.adicCompletion ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective

instance (v : Pl) : CharZero (O v) := ⟨fun m n h => by
  have := congrArg (fun x : O v => (x : v.adicCompletion ℚ)) h
  simpa using this⟩

/-- Integral tuples as finite adeles. -/
noncomputable def j : (∀ v, O v) →+* FiniteAdeleRing ℤ ℚ where
  toFun := ofInt
  map_one' := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_mul' _ _ := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_zero' := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_add' _ _ := FiniteAdeleRing.ext ℚ fun _ => rfl

theorem j_apply (b : ∀ v, O v) (v : Pl) : j b v = (b v : v.adicCompletion ℚ) := rfl

/-- Evaluation at a finite place. -/
noncomputable def ev (v : Pl) : FiniteAdeleRing ℤ ℚ →+* v.adicCompletion ℚ where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_surjective (v : Pl) : Function.Surjective (ev v) := by
  classical
  exact fun c => ⟨fsingle v c, fsingle_same v c⟩

section NonPrincipal

variable (U : Ultrafilter Pl)

theorem integral_memU (hU : ∀ v, ({v} : Set Pl) ∉ U) (x : FiniteAdeleRing ℤ ℚ) : {v : Pl | x v ∈ OS v} ∈ U := by
  have hfin : {v : Pl | ¬ x v ∈ OS v}.Finite := x.cofinite_mem_adicCompletionIntegers
  rw [← Ultrafilter.compl_notMem_iff]
  intro h
  have h' : (⋃ v ∈ {v : Pl | ¬ x v ∈ OS v}, ({v} : Set Pl)) ∈ U := by
    rw [Set.biUnion_of_singleton]
    exact h
  obtain ⟨v, -, hv⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 h'
  exact hU v hv

/-- Truncation is `𝒰`-a.e. equal to any integral tuple agreeing with `x` `𝒰`-a.e. -/
theorem mk_toInt_eq_of_aeU (hU : ∀ v, ({v} : Set Pl) ∉ U) (x : FiniteAdeleRing ℤ ℚ)
    (b : ∀ v, O v) (h : ∀ᶠ v in U, x v = (b v : v.adicCompletion ℚ)) :
    Ideal.Quotient.mk (nilGerm (R := O) U) (toInt x) = Ideal.Quotient.mk (nilGerm (R := O) U) b :=
  mk_eq_of_aeU U (Filter.mem_of_superset (Filter.inter_mem h (integral_memU U hU x))
    fun _ ⟨h1, h2⟩ => Subtype.ext ((coe_toInt_of_mem h2).trans h1))

/-- `ψ_𝒰 : 𝔸_f → ∏_𝒰 𝒪_v`, truncating non-integral coordinates. -/
noncomputable def ψU (hU : ∀ v, ({v} : Set Pl) ∉ U) : FiniteAdeleRing ℤ ℚ →+* UltraN2.UP U O where
  toFun x := Ideal.Quotient.mk _ (toInt x)
  map_one' := (mk_toInt_eq_of_aeU U hU 1 1 (Filter.Eventually.of_forall fun _ => rfl)).trans
    (RingHom.map_one _)
  map_mul' x y := (mk_toInt_eq_of_aeU U hU (x * y) (toInt x * toInt y)
    (Filter.mem_of_superset (Filter.inter_mem (integral_memU U hU x) (integral_memU U hU y))
      fun v ⟨hx, hy⟩ => by
        change x v * y v = (toInt x v : v.adicCompletion ℚ) * (toInt y v : v.adicCompletion ℚ)
        rw [coe_toInt_of_mem hx, coe_toInt_of_mem hy])).trans (RingHom.map_mul _ _ _)
  map_zero' := (mk_toInt_eq_of_aeU U hU 0 0 (Filter.Eventually.of_forall fun _ => rfl)).trans
    (RingHom.map_zero _)
  map_add' x y := (mk_toInt_eq_of_aeU U hU (x + y) (toInt x + toInt y)
    (Filter.mem_of_superset (Filter.inter_mem (integral_memU U hU x) (integral_memU U hU y))
      fun v ⟨hx, hy⟩ => by
        change x v + y v = (toInt x v : v.adicCompletion ℚ) + (toInt y v : v.adicCompletion ℚ)
        rw [coe_toInt_of_mem hx, coe_toInt_of_mem hy])).trans (RingHom.map_add _ _ _)

theorem ψU_surjective (hU : ∀ v, ({v} : Set Pl) ∉ U) : Function.Surjective (ψU U hU) := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨ofInt b, congrArg (Ideal.Quotient.mk (nilGerm (R := O) U)) (toInt_ofInt b)⟩

end NonPrincipal

/-- **The finite adeles of `ℚ` are universally Japanese.** -/
theorem P_139_finiteAdeleRing : P_139 (FiniteAdeleRing ℤ ℚ) := by
  classical
  refine P_139_of_forall_isPrime_exists_quotient fun Q hQ => ?_
  obtain ⟨U, hUQ⟩ := UltraN2.exists_nilGerm_le (Q.comap j)
  have key : ∀ x : FiniteAdeleRing ℤ ℚ, {v | x v = 0} ∈ U → x ∈ Q := by
    intro x hx
    have h1 : j (ind O {v | x v = 0}ᶜ) ∈ Q :=
      hUQ (mem_nilGerm.2 (Filter.mem_of_superset hx fun v hv =>
        ind_apply_eq_zero (by simpa using hv)))
    have hx' : x = x * j (ind O {v | x v = 0}ᶜ) := by
      refine FiniteAdeleRing.ext ℚ fun v => ?_
      by_cases h : x v = 0
      · change x v = x v * _
        rw [h, zero_mul]
      · change x v = x v * ((ind O {v | x v = 0}ᶜ v : O v) : v.adicCompletion ℚ)
        simp [ind, h]
    rw [hx']
    exact Q.mul_mem_left _ h1
  by_cases hp : ∃ v, ({v} : Set Pl) ∈ U
  · obtain ⟨v, hv⟩ := hp
    refine ⟨RingHom.ker (ev v), fun x hx => key x (Filter.mem_of_superset hv ?_),
      P_139_quotient_ker (ev v) (ev_surjective v) (P_139_of_field _)⟩
    intro w hw
    rw [Set.mem_singleton_iff.1 hw]
    exact hx
  · simp only [not_exists] at hp
    refine ⟨RingHom.ker (ψU U hp), fun x hx => key x ?_,
      P_139_quotient_ker (ψU U hp) (ψU_surjective U hp) (UltraN2.P_139_UP U O)⟩
    have h0 : Ideal.Quotient.mk (nilGerm (R := O) U) (toInt x) = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilGerm] at h0
    refine Filter.mem_of_superset (Filter.inter_mem h0 (integral_memU U hp x)) ?_
    rintro v ⟨h1, h2⟩
    have h1' : toInt x v = 0 := h1
    change x v = 0
    rw [← coe_toInt_of_mem h2, h1']
    rfl

end R_151

/-- **`RING_000151 = 𝔸_ℚ` is universally Japanese** (`PROP_000139`): `𝔸_∞` is a finite product of
fields and `𝔸_f` is universally Japanese (`R_151.P_139_finiteAdeleRing`); `P_139` is stable under
finite products (`MP_5_P_139`). -/
@[dart_ring_property]
theorem P_139_R_151 : P_139 R_151 := by
  have hinf : P_139 (InfiniteAdeleRing ℚ) :=
    MP_5_P_139 (fun w : InfinitePlace ℚ => w.Completion) fun w => P_139_of_field _
  exact RingProperty.left_prod_of_MP_5 MP_5_P_139 hinf R_151.P_139_finiteAdeleRing

end DartLean
