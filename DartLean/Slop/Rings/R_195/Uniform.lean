module

public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Rings.R_195.Socle

@[expose] public section

namespace DartLean

/-! # Uniform dimension of Small's ring `R_195`: `4` on the left, `5` on the right

In the parametrization `x = e195 a b c d u v w z` (`a, c, w ∈ ℤ` at `(0,0), (0,2), (2,2)`;
`b, d, u, v, z ∈ 𝔽₂` at `(0,1), (0,3), (1,1), (1,3), (3,3)`):

* **Left: `4`.**  `R = C₀ ⊕ C₁ ⊕ C₂ ⊕ C₃` (the four columns), and each column is uniform: `C₀ ≅ ℤ`;
  `C₁ = {(b, u)}` and `C₃ = {(d, v, z)}` have the simple essential socles `𝔽₂ e₀₁`, `𝔽₂ e₀₃`;
  `C₂ = {(c, w)}` is an essential extension of `{(c, 0)} ≅ ℤ`.
* **Right: `5`.**  The rows `R₁ = {(u, v)}`, `R₂ = {w} ≅ ℤ`, `R₃ = {z}` are uniform, but the
  first row `{(a, b, c, d)}` contains the independent right ideals `T = {c} ≅ ℤ` and `S = {d}`
  (simple), with `T ⊕ S` essential in it.  So `T ⊕ S ⊕ R₁ ⊕ R₂ ⊕ R₃` is an essential sum of five
  uniform right ideals. -/

namespace R_195

open R_195 MulOpposite

/-! ### Coordinates -/

theorem eq_e195 (x : R_195) :
    x = e195 (πa x) (sb x) (sc x) (sd x) (πu x) (sv x) (πw x) (πz x) := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  simp

theorem ext_coords {x y : R_195} (ha : πa x = πa y) (hb : sb x = sb y) (hc : sc x = sc y)
    (hd : sd x = sd y) (hu : πu x = πu y) (hv : sv x = sv y) (hw : πw x = πw y)
    (hz : πz x = πz y) : x = y := by
  rw [eq_e195 x, eq_e195 y, ha, hb, hc, hd, hu, hv, hw, hz]

theorem eq_zero_of_coords {x : R_195} (ha : πa x = 0) (hb : sb x = 0) (hc : sc x = 0)
    (hd : sd x = 0) (hu : πu x = 0) (hv : sv x = 0) (hw : πw x = 0) (hz : πz x = 0) :
    x = 0 := by
  rw [eq_e195 x, ha, hb, hc, hd, hu, hv, hw, hz, ← e195_zero]

theorem coords_zero : πa (0 : R_195) = 0 ∧ sb (0 : R_195) = 0 ∧ sc (0 : R_195) = 0 ∧
    sd (0 : R_195) = 0 ∧ πu (0 : R_195) = 0 ∧ sv (0 : R_195) = 0 ∧ πw (0 : R_195) = 0 ∧
    πz (0 : R_195) = 0 := by
  rw [show (0 : R_195) = e195 0 0 0 0 0 0 0 0 from e195_zero]; simp

@[simp] theorem sb_mul (x y : R_195) : sb (x * y) = (πa x : ZMod 2) * sb y + sb x * πu y := by
  rw [eq_e195 x, eq_e195 y, e195_mul]; simp
@[simp] theorem sc_mul (x y : R_195) : sc (x * y) = πa x * sc y + sc x * πw y := by
  rw [eq_e195 x, eq_e195 y, e195_mul]; simp
@[simp] theorem sd_mul (x y : R_195) :
    sd (x * y) = (πa x : ZMod 2) * sd y + sb x * sv y + sd x * πz y := by
  rw [eq_e195 x, eq_e195 y, e195_mul]; simp
@[simp] theorem sv_mul (x y : R_195) : sv (x * y) = πu x * sv y + sv x * πz y := by
  rw [eq_e195 x, eq_e195 y, e195_mul]; simp
@[simp] theorem πa_mul' (x y : R_195) : πa (x * y) = πa x * πa y := map_mul πa x y
@[simp] theorem πu_mul' (x y : R_195) : πu (x * y) = πu x * πu y := map_mul πu x y
@[simp] theorem πw_mul' (x y : R_195) : πw (x * y) = πw x * πw y := map_mul πw x y
@[simp] theorem πz_mul' (x y : R_195) : πz (x * y) = πz x * πz y := map_mul πz x y

@[simp] theorem sb_add (x y : R_195) : sb (x + y) = sb x + sb y := by
  rw [eq_e195 x, eq_e195 y, e195_add]; simp
@[simp] theorem sc_add (x y : R_195) : sc (x + y) = sc x + sc y := by
  rw [eq_e195 x, eq_e195 y, e195_add]; simp
@[simp] theorem sd_add (x y : R_195) : sd (x + y) = sd x + sd y := by
  rw [eq_e195 x, eq_e195 y, e195_add]; simp
@[simp] theorem sv_add (x y : R_195) : sv (x + y) = sv x + sv y := by
  rw [eq_e195 x, eq_e195 y, e195_add]; simp
@[simp] theorem πa_add' (x y : R_195) : πa (x + y) = πa x + πa y := map_add πa x y
@[simp] theorem πu_add' (x y : R_195) : πu (x + y) = πu x + πu y := map_add πu x y
@[simp] theorem πw_add' (x y : R_195) : πw (x + y) = πw x + πw y := map_add πw x y
@[simp] theorem πz_add' (x y : R_195) : πz (x + y) = πz x + πz y := map_add πz x y

@[simp] theorem πa_zero' : πa (0 : R_195) = 0 := map_zero πa
@[simp] theorem πu_zero' : πu (0 : R_195) = 0 := map_zero πu
@[simp] theorem πw_zero' : πw (0 : R_195) = 0 := map_zero πw
@[simp] theorem πz_zero' : πz (0 : R_195) = 0 := map_zero πz

@[simp] theorem sb_one : sb (1 : R_195) = 0 := by rw [show (1 : R_195) = e195 1 0 0 0 1 0 1 1 from e195_one]; simp
@[simp] theorem sc_one : sc (1 : R_195) = 0 := by rw [show (1 : R_195) = e195 1 0 0 0 1 0 1 1 from e195_one]; simp
@[simp] theorem sd_one : sd (1 : R_195) = 0 := by rw [show (1 : R_195) = e195 1 0 0 0 1 0 1 1 from e195_one]; simp
@[simp] theorem sv_one : sv (1 : R_195) = 0 := by rw [show (1 : R_195) = e195 1 0 0 0 1 0 1 1 from e195_one]; simp

/-! ### Left: the four columns -/

/-- A left or right ideal of `R_195` cut out by the vanishing of some coordinates. -/
def colIdeal (P : R_195 → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ r x, P x → P (r * x)) : Submodule R_195 R_195 where
  carrier := {x | P x}
  zero_mem' := h0
  add_mem' := hadd _ _
  smul_mem' := hmul

def C0 : Submodule R_195 R_195 :=
  colIdeal (fun x => sb x = 0 ∧ sc x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

def C1 : Submodule R_195 R_195 :=
  colIdeal (fun x => πa x = 0 ∧ sc x = 0 ∧ sd x = 0 ∧ sv x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

def C2 : Submodule R_195 R_195 :=
  colIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

def C2' : Submodule R_195 R_195 :=
  colIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

def C3 : Submodule R_195 R_195 :=
  colIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sc x = 0 ∧ πu x = 0 ∧ πw x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- `{πa = 0}`: contains `C₁`, `C₂`, `C₃`. -/
def K0 : Submodule R_195 R_195 :=
  colIdeal (fun x => πa x = 0) (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- `{sb = πu = 0}`: contains `C₂` and `C₃`. -/
def K1 : Submodule R_195 R_195 :=
  colIdeal (fun x => sb x = 0 ∧ πu x = 0) (by simp) (fun x y hx hy => by simp_all)
    (fun r x hx => by simp_all)

/-- `{sc = πw = 0}`: contains `C₃`. -/
def K2 : Submodule R_195 R_195 :=
  colIdeal (fun x => sc x = 0 ∧ πw x = 0) (by simp) (fun x y hx hy => by simp_all)
    (fun r x hx => by simp_all)

theorem isUniform_C0 : IsUniformSubmodule C0 := by
  refine UDC.isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr
    ⟨(e195 1 0 0 0 0 0 0 0 : R_195), ?_, ?_⟩) fun x hx y hy hx0 hy0 => ?_
  · simp [C0, colIdeal]
  · intro h; have := congrArg πa h; simp at this
  · obtain ⟨hxb, hxc, hxd, hxu, hxv, hxw, hxz⟩ := hx
    obtain ⟨hyb, hyc, hyd, hyu, hyv, hyw, hyz⟩ := hy
    have hxa : πa x ≠ 0 := fun h => hx0 (eq_zero_of_coords h hxb hxc hxd hxu hxv hxw hxz)
    have hya : πa y ≠ 0 := fun h => hy0 (eq_zero_of_coords h hyb hyc hyd hyu hyv hyw hyz)
    refine ⟨e195 (πa y) 0 0 0 0 0 0 0, e195 (πa x) 0 0 0 0 0 0 0, ?_, ?_⟩
    · refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul, *, mul_comm]
    · intro h; have := congrArg πa h
      simp [smul_eq_mul] at this
      exact this.elim hya hxa

theorem isUniform_C1 : IsUniformSubmodule C1 := by
  refine UDC.isUniform_of_forall_eq_target (t := e195 0 1 0 0 0 0 0 0) (by simp [C1, colIdeal])
    (fun h => by have := congrArg sb h; simp at this) fun x hx hx0 => ?_
  obtain ⟨ha, hc, hd, hv, hw, hz⟩ := hx
  by_cases hu : πu x = 0
  · have hb : sb x = 1 := DartLean.NielsenACCP.zmod2_eq_one fun hb => hx0 (eq_zero_of_coords ha hb hc hd hu hv hw hz)
    refine ⟨1, ?_⟩
    rw [one_smul, eq_e195 x, ha, hb, hc, hd, hu, hv, hw, hz]
  · refine ⟨e195 0 1 0 0 0 0 0 0, ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [smul_eq_mul, ha, hc, hd, hv, hw, hz, DartLean.NielsenACCP.zmod2_eq_one hu]

theorem isUniform_C2' : IsUniformSubmodule C2' := by
  refine UDC.isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr
    ⟨e195 0 0 1 0 0 0 0 0, by simp [C2', colIdeal], fun h => by
      have := congrArg sc h; simp at this⟩) fun x hx y hy hx0 hy0 => ?_
  obtain ⟨hxa, hxb, hxd, hxu, hxv, hxw, hxz⟩ := hx
  obtain ⟨hya, hyb, hyd, hyu, hyv, hyw, hyz⟩ := hy
  have hxc : sc x ≠ 0 := fun h => hx0 (eq_zero_of_coords hxa hxb h hxd hxu hxv hxw hxz)
  have hyc : sc y ≠ 0 := fun h => hy0 (eq_zero_of_coords hya hyb h hyd hyu hyv hyw hyz)
  refine ⟨e195 (sc y) 0 0 0 0 0 0 0, e195 (sc x) 0 0 0 0 0 0 0, ?_, ?_⟩
  · refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul, *, mul_comm]
  · intro h; have := congrArg sc h
    simp [smul_eq_mul, hxw] at this
    exact this.elim hyc hxc

theorem isUniform_C2 : IsUniformSubmodule C2 := by
  refine UDC.isUniform_of_le_of_forall isUniform_C2' (fun x hx => ?_) fun x hx hx0 => ?_
  · obtain ⟨ha, hb, hd, hu, hv, -, hz⟩ := hx
    exact ⟨ha, hb, hd, hu, hv, hz⟩
  · obtain ⟨ha, hb, hd, hu, hv, hz⟩ := hx
    by_cases hw : πw x = 0
    · exact ⟨1, by rwa [one_smul], by rw [one_smul]; exact ⟨ha, hb, hd, hu, hv, hw, hz⟩⟩
    · refine ⟨e195 0 0 1 0 0 0 0 0, ?_, ?_⟩
      · intro h; have := congrArg sc h
        exact hw (by simpa [smul_eq_mul] using this)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smul_eq_mul, *]

theorem isUniform_C3 : IsUniformSubmodule C3 := by
  refine UDC.isUniform_of_forall_eq_target (t := e195 0 0 0 1 0 0 0 0) (by simp [C3, colIdeal])
    (fun h => by have := congrArg sd h; simp at this) fun x hx hx0 => ?_
  obtain ⟨ha, hb, hc, hu, hw⟩ := hx
  by_cases hz : πz x = 0
  · by_cases hv : sv x = 0
    · have hd : sd x = 1 :=
        DartLean.NielsenACCP.zmod2_eq_one fun hd => hx0 (eq_zero_of_coords ha hb hc hd hu hv hw hz)
      refine ⟨1, ?_⟩
      rw [one_smul, eq_e195 x, ha, hb, hc, hd, hu, hv, hw, hz]
    · refine ⟨e195 0 1 0 0 0 0 0 0, ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [smul_eq_mul, ha, hb, hc, hu, hw, hz, DartLean.NielsenACCP.zmod2_eq_one hv]
  · refine ⟨e195 0 0 0 1 0 0 0 0, ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [smul_eq_mul, ha, hb, hc, hu, hw, DartLean.NielsenACCP.zmod2_eq_one hz]

theorem top_eq : (⊤ : Submodule R_195 R_195) = C0 ⊔ (C1 ⊔ (C2 ⊔ C3)) := by
  refine (eq_top_iff.mpr fun x _ => ?_).symm
  have hx : x = e195 (πa x) 0 0 0 0 0 0 0 + (e195 0 (sb x) 0 0 (πu x) 0 0 0 +
      (e195 0 0 (sc x) 0 0 0 (πw x) 0 + e195 0 0 0 (sd x) 0 (sv x) 0 (πz x))) := by
    rw [e195_add, e195_add, e195_add]; simpa using eq_e195 x
  rw [hx]
  refine Submodule.add_mem_sup (by simp [C0, colIdeal]) (Submodule.add_mem_sup
    (by simp [C1, colIdeal]) (Submodule.add_mem_sup (by simp [C2, colIdeal])
      (by simp [C3, colIdeal])))

end R_195

namespace R_195

open R_195 MulOpposite

/-! ### Right: the rows -/

/-- A right ideal of `R_195` (a left ideal of `R_195ᵐᵒᵖ`) cut out by a coordinate condition. -/
def rowIdeal (P : R_195 → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ r x, P x → P (x * r)) : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ where
  carrier := {w | P w.unop}
  zero_mem' := h0
  add_mem' {a b} ha hb := hadd a.unop b.unop ha hb
  smul_mem' r w hw := by
    change P (w.unop * r.unop)
    exact hmul _ _ hw

theorem mem_rowIdeal {P : R_195 → Prop} {h0 hadd hmul} {w : R_195ᵐᵒᵖ} :
    w ∈ rowIdeal P h0 hadd hmul ↔ P w.unop := Iff.rfl

/-- `T = {c}` (entry `(0,2)`). -/
def RT : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- `S = {d}` (entry `(0,3)`). -/
def RS : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sc x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- The second row `{(u, v)}`. -/
def R1 : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sc x = 0 ∧ sd x = 0 ∧ πw x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- The third row `{w}`. -/
def R2 : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sc x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πz x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

/-- The fourth row `{z}`. -/
def R3 : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sc x = 0 ∧ sd x = 0 ∧ πu x = 0 ∧ sv x = 0 ∧ πw x = 0)
    (by simp) (fun x y hx hy => by simp_all) (fun r x hx => by simp_all)

def KT : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sc x = 0) (by simp) (fun x y hx hy => by simp_all)
    (fun r x hx => by simp_all)

def KS : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πa x = 0 ∧ sb x = 0 ∧ sd x = 0) (by simp) (fun x y hx hy => by simp_all)
    (fun r x hx => by simp_all)

def K1' : Submodule R_195ᵐᵒᵖ R_195ᵐᵒᵖ :=
  rowIdeal (fun x => πu x = 0 ∧ sv x = 0) (by simp) (fun x y hx hy => by simp_all)
    (fun r x hx => by simp_all)

theorem unop_eq_zero {w : R_195ᵐᵒᵖ} (h : w.unop = 0) : w = 0 := unop_injective h

theorem isUniform_RT : IsUniformSubmodule RT := by
  refine UDC.isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr
    ⟨op (e195 0 0 1 0 0 0 0 0), by simp [RT, rowIdeal], fun h => by
      have := congrArg (fun w => sc w.unop) h; simp at this⟩) fun x hx y hy hx0 hy0 => ?_
  obtain ⟨hxa, hxb, hxd, hxu, hxv, hxw, hxz⟩ := hx
  obtain ⟨hya, hyb, hyd, hyu, hyv, hyw, hyz⟩ := hy
  have hxc : sc x.unop ≠ 0 := fun h => hx0 (unop_eq_zero
    (eq_zero_of_coords hxa hxb h hxd hxu hxv hxw hxz))
  have hyc : sc y.unop ≠ 0 := fun h => hy0 (unop_eq_zero
    (eq_zero_of_coords hya hyb h hyd hyu hyv hyw hyz))
  refine ⟨op (e195 0 0 0 0 0 0 (sc y.unop) 0), op (e195 0 0 0 0 0 0 (sc x.unop) 0), ?_, ?_⟩
  · apply unop_injective
    refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul, *, mul_comm]
  · intro h; have := congrArg (fun w => sc w.unop) h
    simp [smul_eq_mul, hxa] at this
    exact this.elim hxc hyc

theorem isUniform_RS : IsUniformSubmodule RS := by
  refine UDC.isUniform_of_forall_eq_target (t := op (e195 0 0 0 1 0 0 0 0)) (by simp [RS, rowIdeal])
    (fun h => by have := congrArg (fun w => sd w.unop) h; simp at this) fun x hx hx0 => ?_
  obtain ⟨ha, hb, hc, hu, hv, hw, hz⟩ := hx
  have hd : sd x.unop = 1 := DartLean.NielsenACCP.zmod2_eq_one fun hd => hx0 (unop_eq_zero
    (eq_zero_of_coords ha hb hc hd hu hv hw hz))
  refine ⟨1, ?_⟩
  rw [one_smul, ← op_unop x, eq_e195 x.unop, ha, hb, hc, hd, hu, hv, hw, hz]

theorem isUniform_R1 : IsUniformSubmodule R1 := by
  refine UDC.isUniform_of_forall_eq_target (t := op (e195 0 0 0 0 0 1 0 0)) (by simp [R1, rowIdeal])
    (fun h => by have := congrArg (fun w => sv w.unop) h; simp at this) fun x hx hx0 => ?_
  obtain ⟨ha, hb, hc, hd, hw, hz⟩ := hx
  by_cases hu : πu x.unop = 0
  · have hv : sv x.unop = 1 := DartLean.NielsenACCP.zmod2_eq_one fun hv => hx0 (unop_eq_zero
      (eq_zero_of_coords ha hb hc hd hu hv hw hz))
    refine ⟨1, ?_⟩
    rw [one_smul, ← op_unop x, eq_e195 x.unop, ha, hb, hc, hd, hu, hv, hw, hz]
  · refine ⟨op (e195 0 0 0 0 0 1 0 0), unop_injective (ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp [smul_eq_mul, ha, hb, hc, hd, hw, hz, DartLean.NielsenACCP.zmod2_eq_one hu]

theorem isUniform_R2 : IsUniformSubmodule R2 := by
  refine UDC.isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr
    ⟨op (e195 0 0 0 0 0 0 1 0), by simp [R2, rowIdeal], fun h => by
      have := congrArg (fun w => πw w.unop) h; simp at this⟩) fun x hx y hy hx0 hy0 => ?_
  obtain ⟨hxa, hxb, hxc, hxd, hxu, hxv, hxz⟩ := hx
  obtain ⟨hya, hyb, hyc, hyd, hyu, hyv, hyz⟩ := hy
  have hxw : πw x.unop ≠ 0 := fun h => hx0 (unop_eq_zero
    (eq_zero_of_coords hxa hxb hxc hxd hxu hxv h hxz))
  have hyw : πw y.unop ≠ 0 := fun h => hy0 (unop_eq_zero
    (eq_zero_of_coords hya hyb hyc hyd hyu hyv h hyz))
  refine ⟨op (e195 0 0 0 0 0 0 (πw y.unop) 0), op (e195 0 0 0 0 0 0 (πw x.unop) 0), ?_, ?_⟩
  · apply unop_injective
    refine ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul, *, mul_comm]
  · intro h; have := congrArg (fun w => πw w.unop) h
    simp [smul_eq_mul] at this
    exact this.elim hxw hyw

theorem isUniform_R3 : IsUniformSubmodule R3 := by
  refine UDC.isUniform_of_forall_eq_target (t := op (e195 0 0 0 0 0 0 0 1)) (by simp [R3, rowIdeal])
    (fun h => by have := congrArg (fun w => πz w.unop) h; simp at this) fun x hx hx0 => ?_
  obtain ⟨ha, hb, hc, hd, hu, hv, hw⟩ := hx
  have hz : πz x.unop = 1 := DartLean.NielsenACCP.zmod2_eq_one fun hz => hx0 (unop_eq_zero
    (eq_zero_of_coords ha hb hc hd hu hv hw hz))
  refine ⟨1, ?_⟩
  rw [one_smul, ← op_unop x, eq_e195 x.unop, ha, hb, hc, hd, hu, hv, hw, hz]

end R_195

end DartLean
