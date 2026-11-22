module

public import DartLean.Slop.Rings.R_100082.Def
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.RingProperties.P_79.Meta

@[expose] public section

/-! # `R_100082 = ∏ᵢ Mat_{i+1}(𝔽₂)`: properties

* not a left V ring (`not_P_75_left_R_100082`), although every factor is (`P_75_Rg`);
* not left FPF (`not_P_79_left_R_100082`), although every factor is (`P_79_Rg`).

These refute `MP_6` for `P_75` and `P_79` (`not_MP_6_P_75`, `not_MP_6_P_79`). -/

universe u

namespace DartLean

open Filter Matrix

namespace R_100082

/-! ## Not a left V ring (refutes `MP_6 P_75`)

**Result.**  `MP_6` fails for `PROP_000075` ("V ring"): the family `Rᵢ = Mat_{i+1}(𝔽₂)` consists of
semisimple — hence V — rings, but `∏ᵢ Mat_{i+1}(𝔽₂)` is not a left V ring.  This settles the cell.

## The mathematics

`MP_5 P_75` is true (`MP_5_P_75`) by the coordinate-idempotent splitting; the obstruction at `MP_6`
is the simple modules `S` of `A = ∏ᵢRᵢ` with `eᵢ • S = 0` for *every* coordinate idempotent `eᵢ`.
Such an `S` is a module over the reduced product `∏ᵢRᵢ / ⊕ᵢRᵢ`, and (Zorn on the Boolean algebra of
supports) the failure is always visible in an **ultraproduct** `∏ᵢRᵢ / 𝒰`.

For `Rᵢ = Mat_{i+1}(k)` the ultraproduct is the ring of *internal* endomorphisms of a hyperfinite
dimensional `K = ∏ᵢk/𝒰`-vector space `V = ∏ᵢk^{i+1}/𝒰`, and it reproduces exactly the classical
reason that `End_k(V)` is not a left V ring for `V` of infinite dimension: the simple module `V`
embeds essentially, but not onto, in its **double dual** `Hom_K(V^*, K)`, where `V^*` is the
internal dual.  Concretely, with `k = 𝔽₂` (so `K = 𝔽₂` and `V^* ≅ V`), put

* `Uq := (∏ᵢ k^{i+1}) / 𝒰` — an `A`-module and a `𝔽₂`-vector space,
* `Mdual := Uq →ₗ[𝔽₂] 𝔽₂`, an `A`-module via the *transpose* (`vecMul`) action on `Uq`,
* `ev : Uq →ₗ[A] Mdual`, `ev y ξ = 𝒰-lim ⟨ξᵢ, yᵢ⟩`.

The rank-one matrices of `A` give the key fact `exists_smul_eq`: **every nonzero `φ : Mdual`
generates a submodule containing the whole range of `ev`** (take `aᵢ = yᵢ ⊗ ξ₀ᵢ`, an outer
product).  So `range ev` is contained in every nonzero submodule, in particular in every coatom
(a coatom cannot be `⊥`, since `range ev` is neither `⊥` nor `⊤`).  It is not `⊥` because the
pairing is nondegenerate, and it is not `⊤` by **Erdős–Kaplansky** (`rank_lt_rank_dual`): `Uq` has
infinite `𝔽₂`-dimension, so its dual has strictly larger rank and `ev` cannot be onto.  Hence

`sInf {coatoms of Mdual} ≠ ⊥`, i.e. `Mdual` has nonzero radical, i.e. `A` is not a left V ring.

## Where the hypotheses are used

* `𝒰` non-principal (`mem_Uf_of_le`) is what makes `Uq` infinite-dimensional; for a principal
  ultrafilter `Uq = k^{n+1}` is finite-dimensional and self-dual, and nothing fails.
* `k = 𝔽₂` is only a convenience: it makes `K = ∏ᵢk/𝒰` equal to `k` (so `𝒰`-limits land in `k`
  itself) and identifies `V^*` with `V` via the standard bilinear form.
-/

/-! ## The ultrafilter and its limits -/

/-- A non-principal ultrafilter on the index type. -/
noncomputable def Uf : Ultrafilter Ix.{u} := Ultrafilter.map ULift.up (Filter.hyperfilter ℕ)

/-- Non-principality, in the only form used: every "eventually large dimension" set is large. -/
theorem mem_Uf_of_le (n : ℕ) : {i : Ix.{u} | n ≤ dm i} ∈ Uf.{u} := by
  have : (ULift.up ⁻¹' {i : Ix.{u} | n ≤ dm i}) ∈ (Filter.hyperfilter ℕ) := by
    refine Filter.mem_hyperfilter_of_finite_compl ?_
    refine Set.Finite.subset (Set.finite_Iio n) ?_
    intro m hm
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, dm] at hm
    simpa using Nat.lt_of_succ_le (Nat.not_le.mp hm).le
  exact this

/-- The `𝒰`-limit of an `𝔽₂`-valued sequence. -/
noncomputable def ulim (f : Ix.{u} → Fld.{u}) : Fld.{u} := by
  classical
  exact if {i | f i = 1} ∈ Uf.{u} then 1 else 0

theorem ulim_mem (f : Ix.{u} → Fld.{u}) : {i | f i = ulim f} ∈ Uf.{u} := by
  classical
  unfold ulim
  split
  · rename_i h; simpa using h
  · rename_i h
    have hc : {i : Ix.{u} | f i = 1}ᶜ ∈ Uf.{u} := Ultrafilter.compl_mem_iff_notMem.mpr h
    refine Filter.mem_of_superset hc ?_
    intro i hi
    have : f i ≠ 1 := hi
    by_contra hne
    exact this (Fld.eq_one_of_ne_zero (by simpa using hne))

/-- The `𝒰`-limit is the unique value attained on a large set. -/
theorem ulim_eq {f : Ix.{u} → Fld.{u}} {c : Fld.{u}} (h : {i | f i = c} ∈ Uf.{u}) :
    ulim f = c := by
  have := Ultrafilter.nonempty_of_mem (Filter.inter_mem h (ulim_mem f))
  obtain ⟨i, hi1, hi2⟩ := this
  exact hi2 ▸ hi1

theorem ulim_const (c : Fld.{u}) : ulim (fun _ : Ix.{u} => c) = c :=
  ulim_eq (Filter.univ_mem' fun _ => rfl)

theorem ulim_add (f g : Ix.{u} → Fld.{u}) :
    ulim (fun i => f i + g i) = ulim f + ulim g := by
  refine ulim_eq (Filter.mem_of_superset (Filter.inter_mem (ulim_mem f) (ulim_mem g)) ?_)
  rintro i ⟨h1, h2⟩
  change f i + g i = _
  rw [show f i = ulim f from h1, show g i = ulim g from h2]

theorem ulim_smul (c : Fld.{u}) (f : Ix.{u} → Fld.{u}) :
    ulim (fun i => c * f i) = c * ulim f := by
  refine ulim_eq (Filter.mem_of_superset (ulim_mem f) ?_)
  intro i h1
  change c * f i = _
  rw [show f i = ulim f from h1]

/-! ## The ultraproduct module `Uq = (∏ᵢ 𝔽₂^{i+1})/𝒰` -/

/-- The `𝒰`-null vectors form an `R_100082`-submodule of `Wv`. -/
def Nsub : Submodule R_100082.{u} Wv.{u} where
  carrier := {v | {i | v i = 0} ∈ Uf.{u}}
  add_mem' {a b} ha hb := by
    refine Filter.mem_of_superset (Filter.inter_mem ha hb) ?_
    rintro i ⟨hi1, hi2⟩
    change a i + b i = 0
    rw [show a i = 0 from hi1, show b i = 0 from hi2, add_zero]
  zero_mem' := Filter.univ_mem' fun _ => rfl
  smul_mem' c v hv := by
    refine Filter.mem_of_superset hv ?_
    intro i hi
    change (c • v) i = 0
    rw [show (c • v) i = c i • v i from rfl, show v i = 0 from hi, smul_zero]

theorem mem_Nsub {v : Wv.{u}} : v ∈ Nsub.{u} ↔ {i | v i = 0} ∈ Uf.{u} := Iff.rfl

/-- The ultraproduct `∏ᵢ 𝔽₂^{i+1} / 𝒰`, as an `R_100082`-module. -/
def Uq : Type u := Wv.{u} ⧸ Nsub.{u}

instance : AddCommGroup Uq.{u} := inferInstanceAs (AddCommGroup (Wv.{u} ⧸ Nsub.{u}))

instance : Module R_100082.{u} Uq.{u} := inferInstanceAs (Module R_100082.{u} (Wv.{u} ⧸ Nsub.{u}))

/-- The quotient map. -/
def mk (v : Wv.{u}) : Uq.{u} := Submodule.Quotient.mk v

theorem mk_surjective : Function.Surjective (mk : Wv.{u} → Uq.{u}) :=
  Submodule.Quotient.mk_surjective _

theorem mk_add (v w : Wv.{u}) : mk (v + w) = mk v + mk w := rfl

theorem mk_smul (a : R_100082.{u}) (v : Wv.{u}) : mk (a • v) = a • mk v := rfl

theorem mk_eq_zero_iff {v : Wv.{u}} : mk v = 0 ↔ {i | v i = 0} ∈ Uf.{u} :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk_of {v w : Wv.{u}} (h : {i | v i = w i} ∈ Uf.{u}) : mk v = mk w := by
  refine (Submodule.Quotient.eq _).mpr ?_
  rw [mem_Nsub]
  refine Filter.mem_of_superset h ?_
  intro i hi
  change v i - w i = 0
  rw [show v i = w i from hi, sub_self]

/-! ## The `𝔽₂`-structure on `Uq`, via scalar matrices -/

/-- `𝔽₂` sits in the product ring as the scalar matrices. -/
def scalarHom : Fld.{u} →+* R_100082.{u} := RingHom.pi fun i => Matrix.scalar (Fin (dm i))

theorem scalar_mulVec {n : ℕ} (c : Fld.{u}) (w : Fin n → Fld.{u}) :
    (Matrix.scalar (Fin n) c) *ᵥ w = c • w := by
  ext j
  simp [Matrix.mulVec, Matrix.scalar_apply, Matrix.diagonal, dotProduct, Finset.sum_ite_eq]

theorem scalarHom_smul (c : Fld.{u}) (v : Wv.{u}) : scalarHom c • v = fun i => c • v i := by
  funext i
  exact scalar_mulVec c (v i)

noncomputable instance : Module Fld.{u} Uq.{u} := Module.compHom Uq.{u} scalarHom

theorem fld_smul_def (c : Fld.{u}) (x : Uq.{u}) : c • x = scalarHom c • x := rfl

theorem fld_smul_mk (c : Fld.{u}) (v : Wv.{u}) : c • mk v = mk (fun i => c • v i) := by
  rw [fld_smul_def, ← mk_smul, scalarHom_smul]

/-! ## The transpose (right) action of `R_100082` on `Uq` -/

/-- The right action `ξ ↦ ξ ᵥ* a`, coordinatewise. -/
def rac (v : Wv.{u}) (a : R_100082.{u}) : Wv.{u} := fun i => (v i) ᵥ* (a i)

theorem rac_one (v : Wv.{u}) : rac v 1 = v := by
  funext i; exact Matrix.vecMul_one _

theorem rac_mul (v : Wv.{u}) (a b : R_100082.{u}) : rac v (a * b) = rac (rac v a) b := by
  funext i; exact (Matrix.vecMul_vecMul _ _ _).symm

theorem rac_add_left (v w : Wv.{u}) (a : R_100082.{u}) : rac (v + w) a = rac v a + rac w a := by
  funext i; exact Matrix.add_vecMul _ _ _

theorem rac_add_right (v : Wv.{u}) (a b : R_100082.{u}) : rac v (a + b) = rac v a + rac v b := by
  funext i; exact Matrix.vecMul_add _ _ _

theorem rac_zero_left (a : R_100082.{u}) : rac (0 : Wv.{u}) a = 0 := by
  funext i; exact Matrix.zero_vecMul _

theorem rac_zero_right (v : Wv.{u}) : rac v 0 = 0 := by
  funext i; exact Matrix.vecMul_zero _

theorem rac_sub_left (v w : Wv.{u}) (a : R_100082.{u}) : rac (v - w) a = rac v a - rac w a := by
  funext i
  simp only [rac, Pi.sub_apply, Matrix.sub_vecMul]

theorem rac_fld_smul (c : Fld.{u}) (v : Wv.{u}) (a : R_100082.{u}) :
    rac (fun i => c • v i) a = fun i => c • (rac v a i) := by
  funext i
  exact Matrix.smul_vecMul _ _ _

theorem rac_mem_Nsub {v : Wv.{u}} (hv : v ∈ Nsub.{u}) (a : R_100082.{u}) : rac v a ∈ Nsub.{u} := by
  refine Filter.mem_of_superset hv ?_
  intro i hi
  change (v i) ᵥ* (a i) = 0
  rw [show v i = 0 from hi, Matrix.zero_vecMul]

/-- The transpose action, descended to the ultraproduct. -/
noncomputable def racq (a : R_100082.{u}) (x : Uq.{u}) : Uq.{u} :=
  Quotient.liftOn' (show Wv.{u} ⧸ Nsub.{u} from x) (fun v => mk (rac v a)) <| by
    intro v w h
    have hvw : v - w ∈ Nsub.{u} := (Submodule.quotientRel_def _).mp h
    have := rac_mem_Nsub hvw a
    rw [rac_sub_left] at this
    exact (Submodule.Quotient.eq _).mpr this

@[simp] theorem racq_mk (a : R_100082.{u}) (v : Wv.{u}) : racq a (mk v) = mk (rac v a) := rfl

theorem racq_one (x : Uq.{u}) : racq 1 x = x := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [racq_mk, rac_one]

theorem racq_mul (a b : R_100082.{u}) (x : Uq.{u}) : racq (a * b) x = racq b (racq a x) := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [racq_mk, racq_mk, racq_mk, rac_mul]

theorem racq_add (a : R_100082.{u}) (x y : Uq.{u}) : racq a (x + y) = racq a x + racq a y := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  obtain ⟨w, rfl⟩ := mk_surjective y
  rw [← mk_add, racq_mk, racq_mk, racq_mk, rac_add_left, mk_add]

theorem racq_add_ring (a b : R_100082.{u}) (x : Uq.{u}) : racq (a + b) x = racq a x + racq b x := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [racq_mk, racq_mk, racq_mk, rac_add_right, mk_add]

theorem racq_zero_ring (x : Uq.{u}) : racq 0 x = 0 := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [racq_mk, rac_zero_right]
  rfl

theorem racq_zero (a : R_100082.{u}) : racq a (0 : Uq.{u}) = 0 := by
  have : (0 : Uq.{u}) = mk 0 := rfl
  rw [this, racq_mk, rac_zero_left]

theorem racq_fld_smul (c : Fld.{u}) (a : R_100082.{u}) (x : Uq.{u}) :
    racq a (c • x) = c • racq a x := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [fld_smul_mk, racq_mk, racq_mk, rac_fld_smul, fld_smul_mk]

/-! ## The dual module `Mdual = Hom_{𝔽₂}(Uq, 𝔽₂)` -/

/-- The `𝔽₂`-dual of the ultraproduct, an `R_100082`-module via the transpose action. -/
abbrev Mdual : Type u := Uq.{u} →ₗ[Fld.{u}] Fld.{u}

/-- The `R_100082`-action on `Mdual`: `(a • φ) ξ = φ (ξ ᵥ* a)`. -/
noncomputable instance : Module R_100082.{u} Mdual.{u} where
  smul a φ :=
    { toFun := fun x => φ (racq a x)
      map_add' := fun x y => by rw [racq_add, map_add]
      map_smul' := fun c x => by rw [racq_fld_smul, map_smul]; rfl }
  one_smul φ := LinearMap.ext fun x => by
    change φ (racq 1 x) = φ x
    rw [racq_one]
  mul_smul a b φ := LinearMap.ext fun x => by
    change φ (racq (a * b) x) = φ (racq b (racq a x))
    rw [racq_mul]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun x => by
    change φ (racq (a + b) x) = φ (racq a x) + φ (racq b x)
    rw [racq_add_ring, map_add]
  zero_smul φ := LinearMap.ext fun x => by
    change φ (racq 0 x) = 0
    rw [racq_zero_ring, map_zero]

theorem Mdual_smul_apply (a : R_100082.{u}) (φ : Mdual.{u}) (x : Uq.{u}) :
    (a • φ) x = φ (racq a x) := rfl

/-! ## The pairing and the canonical embedding `ev : Uq → Mdual` -/

/-- The `𝒰`-limit of the coordinatewise dot products. -/
noncomputable def pairW (z y : Wv.{u}) : Fld.{u} := ulim fun i => (z i) ⬝ᵥ (y i)

theorem pairW_zero_right {z y : Wv.{u}} (hy : y ∈ Nsub.{u}) : pairW z y = 0 := by
  refine ulim_eq (Filter.mem_of_superset hy ?_)
  intro i hi
  change (z i) ⬝ᵥ (y i) = 0
  rw [show y i = 0 from hi, dotProduct_zero]

theorem pairW_congr_left {z z' y : Wv.{u}} (h : z - z' ∈ Nsub.{u}) : pairW z y = pairW z' y := by
  have hset : {i : Ix.{u} | (z i) ⬝ᵥ (y i) = (z' i) ⬝ᵥ (y i)} ∈ Uf.{u} := by
    refine Filter.mem_of_superset h ?_
    intro i hi
    have hz : z i - z' i = 0 := hi
    rw [sub_eq_zero] at hz
    change (z i) ⬝ᵥ (y i) = (z' i) ⬝ᵥ (y i)
    rw [hz]
  refine ulim_eq (Filter.mem_of_superset
    (Filter.inter_mem hset (ulim_mem (fun i => (z' i) ⬝ᵥ (y i)))) ?_)
  rintro i ⟨h1, h2⟩
  change (z i) ⬝ᵥ (y i) = pairW z' y
  rw [show (z i) ⬝ᵥ (y i) = (z' i) ⬝ᵥ (y i) from h1]
  exact h2

/-- The pairing, descended in its first argument. -/
noncomputable def evFun (y : Wv.{u}) (x : Uq.{u}) : Fld.{u} :=
  Quotient.liftOn' (show Wv.{u} ⧸ Nsub.{u} from x) (fun z => pairW z y)
    (fun _ _ h => pairW_congr_left ((Submodule.quotientRel_def _).mp h))

@[simp] theorem evFun_mk (y z : Wv.{u}) : evFun y (mk z) = pairW z y := rfl

/-- `ev y : Uq →ₗ[𝔽₂] 𝔽₂`. -/
noncomputable def evM (y : Wv.{u}) : Mdual.{u} where
  toFun := evFun y
  map_add' x x' := by
    obtain ⟨z, rfl⟩ := mk_surjective x
    obtain ⟨z', rfl⟩ := mk_surjective x'
    rw [← mk_add, evFun_mk, evFun_mk, evFun_mk]
    change ulim (fun i => ((z + z') i) ⬝ᵥ (y i)) = _
    rw [show (fun i => ((z + z') i) ⬝ᵥ (y i))
        = (fun i => (z i) ⬝ᵥ (y i) + (z' i) ⬝ᵥ (y i)) from
      funext fun i => add_dotProduct _ _ _]
    exact ulim_add _ _
  map_smul' c x := by
    obtain ⟨z, rfl⟩ := mk_surjective x
    rw [fld_smul_mk, evFun_mk, evFun_mk, RingHom.id_apply, smul_eq_mul]
    change ulim (fun i => (c • z i) ⬝ᵥ (y i)) = _
    rw [show (fun i => (c • z i) ⬝ᵥ (y i)) = (fun i => c * ((z i) ⬝ᵥ (y i))) from
      funext fun i => by rw [smul_dotProduct, smul_eq_mul]]
    exact ulim_smul _ _

@[simp] theorem evM_apply (y z : Wv.{u}) : evM y (mk z) = pairW z y := rfl

/-- `ev : Wv →ₗ[R_100082] Mdual`. -/
noncomputable def evWl : Wv.{u} →ₗ[R_100082.{u}] Mdual.{u} where
  toFun := evM
  map_add' y y' := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := mk_surjective x
    change pairW z (y + y') = pairW z y + pairW z y'
    change ulim (fun i => (z i) ⬝ᵥ ((y + y') i)) = _
    rw [show (fun i => (z i) ⬝ᵥ ((y + y') i))
        = (fun i => (z i) ⬝ᵥ (y i) + (z i) ⬝ᵥ (y' i)) from
      funext fun i => dotProduct_add _ _ _]
    exact ulim_add _ _
  map_smul' a y := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := mk_surjective x
    change pairW z (a • y) = evM y (racq a (mk z))
    rw [racq_mk, evM_apply]
    change ulim (fun i => (z i) ⬝ᵥ ((a • y) i)) = ulim (fun i => ((rac z a) i) ⬝ᵥ (y i))
    exact congrArg ulim (funext fun i => dotProduct_mulVec _ _ _)

/-- The canonical `R_100082`-linear map `Uq → Mdual`. -/
noncomputable def evq : Uq.{u} →ₗ[R_100082.{u}] Mdual.{u} :=
  Nsub.liftQ evWl (by
    intro y hy
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := mk_surjective x
    change pairW z y = 0
    exact pairW_zero_right hy)

@[simp] theorem evq_mk (y : Wv.{u}) : evq (mk y) = evM y := rfl

/-- `mk` as an `𝔽₂`-linear map. -/
noncomputable def mkL : Wv.{u} →ₗ[Fld.{u}] Uq.{u} where
  toFun := mk
  map_add' := mk_add
  map_smul' c v := (fld_smul_mk c v).symm

/-- `ev` as an `𝔽₂`-linear map (`𝔽₂` acts through the scalar matrices). -/
noncomputable def evqF : Uq.{u} →ₗ[Fld.{u}] Mdual.{u} where
  toFun := evq
  map_add' := map_add evq
  map_smul' c x := by
    obtain ⟨z, rfl⟩ := mk_surjective x
    refine LinearMap.ext fun x' => ?_
    obtain ⟨z', rfl⟩ := mk_surjective x'
    rw [RingHom.id_apply, fld_smul_mk, evq_mk, evq_mk, evM_apply]
    change ulim (fun i => (z' i) ⬝ᵥ (c • z i)) = (c • evM z) (mk z')
    rw [LinearMap.smul_apply, evM_apply, smul_eq_mul]
    rw [show (fun i => (z' i) ⬝ᵥ (c • z i)) = (fun i => c * ((z' i) ⬝ᵥ (z i))) from
      funext fun i => by rw [dotProduct_smul, smul_eq_mul]]
    exact ulim_smul _ _

/-! ## The key computation: rank-one matrices move any nonzero functional onto `range ev` -/

/-- **Every nonzero `φ : Mdual` generates a submodule containing the whole range of `ev`.**
The witness is the outer product `aᵢ = yᵢ ⊗ ξ₀ᵢ`, where `φ ξ₀ = 1`: then `ξ ᵥ* a = ⟨ξ, y⟩ ξ₀`,
so `(a • φ) ξ = ⟨ξ, y⟩ = (ev y) ξ`. -/
theorem exists_smul_eq (φ : Mdual.{u}) (hφ : φ ≠ 0) (y : Uq.{u}) :
    ∃ a : R_100082.{u}, a • φ = evq y := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hc
    exact hφ (LinearMap.ext fun x => by simpa using not_exists.mp hc x)
  obtain ⟨z₀, rfl⟩ := mk_surjective x₀
  obtain ⟨w, rfl⟩ := mk_surjective y
  refine ⟨fun i => Matrix.vecMulVec (w i) (z₀ i), LinearMap.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [Mdual_smul_apply, racq_mk, evq_mk, evM_apply]
  have hrac : rac z (fun i => Matrix.vecMulVec (w i) (z₀ i))
      = fun i => ((z i) ⬝ᵥ (w i)) • z₀ i :=
    funext fun i => Matrix.vecMul_vecMulVec _ _ _
  have hmk : mk (rac z (fun i => Matrix.vecMulVec (w i) (z₀ i))) = (pairW z w) • mk z₀ := by
    rw [hrac, fld_smul_mk]
    refine mk_eq_mk_of (Filter.mem_of_superset (ulim_mem (fun i => (z i) ⬝ᵥ (w i))) ?_)
    intro i hi
    change ((z i) ⬝ᵥ (w i)) • z₀ i = (pairW z w) • z₀ i
    rw [show (z i) ⬝ᵥ (w i) = pairW z w from hi]
  rw [hmk, map_smul, Fld.eq_one_of_ne_zero hx₀, smul_eq_mul, mul_one]

/-! ## The range of `ev`: inside every nonzero submodule, but neither `⊥` nor `⊤` -/

/-- The image of the canonical embedding. -/
noncomputable def Srange : Submodule R_100082.{u} Mdual.{u} := LinearMap.range evq

theorem Srange_le_of_ne_bot {P : Submodule R_100082.{u} Mdual.{u}} (hP : P ≠ ⊥) : Srange.{u} ≤ P := by
  obtain ⟨φ, hφP, hφ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  rintro ψ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := exists_smul_eq φ hφ y
  rw [← ha]
  exact P.smul_mem a hφP

/-- The `n`-th standard basis vector in every coordinate (zero where `n` is out of range). -/
def evec (n : ℕ) : Wv.{u} := fun _ r => if (r : ℕ) = n then 1 else 0

theorem bvec_dot {j : ℕ} {i : Ix.{u}} (h : j < dm i) : (DartLean.R_100082.evec j i) ⬝ᵥ (DartLean.R_100082.evec j i) = 1 := by
  rw [dotProduct, Finset.sum_eq_single (⟨j, h⟩ : Fin (dm i))]
  · simp [DartLean.R_100082.evec]
  · intro b _ hb
    have hbj : (b : ℕ) ≠ j := fun hc => hb (Fin.ext hc)
    simp [DartLean.R_100082.evec, hbj]
  · intro hcon
    exact absurd (Finset.mem_univ _) hcon

theorem Srange_ne_bot : Srange.{u} ≠ ⊥ := by
  intro h
  have hz : evq (mk (DartLean.R_100082.evec 0)) = 0 := by
    have : evq (mk (DartLean.R_100082.evec (0 : ℕ))) ∈ Srange.{u} := ⟨_, rfl⟩
    rw [h] at this
    simpa using this
  have hone : evq (mk (DartLean.R_100082.evec (0 : ℕ))) (mk (DartLean.R_100082.evec (0 : ℕ))) = 1 := by
    rw [evq_mk, evM_apply]
    change ulim (fun i => (DartLean.R_100082.evec (0 : ℕ) i) ⬝ᵥ (DartLean.R_100082.evec (0 : ℕ) i)) = 1
    rw [show (fun i : Ix.{u} => (DartLean.R_100082.evec (0 : ℕ) i) ⬝ᵥ (DartLean.R_100082.evec (0 : ℕ) i)) = (fun _ => (1 : Fld.{u})) from
      funext fun i => bvec_dot (dm_pos i)]
    exact ulim_const 1
  rw [hz] at hone
  exact one_ne_zero hone.symm

/-- The coordinate vectors are `𝔽₂`-independent in the ultraproduct — this is exactly where
non-principality of `𝒰` is used. -/
theorem bvec_indep : LinearIndependent Fld.{u} (fun j : ℕ => mk (DartLean.R_100082.evec.{u} j)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum j₀ hj₀
  have hsum' : mk (∑ j ∈ s, c j • DartLean.R_100082.evec.{u} j) = 0 := by
    have : mkL.{u} (∑ j ∈ s, c j • DartLean.R_100082.evec.{u} j) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
      exact map_smul mkL (c j) (DartLean.R_100082.evec j)
    exact this
  rw [mk_eq_zero_iff] at hsum'
  set n := (s.sup id) + 1 with hn
  obtain ⟨i, hi1, hi2⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem hsum' (mem_Uf_of_le.{u} n))
  have hlt : j₀ < dm i := by
    have h1 : j₀ ≤ s.sup id := Finset.le_sup (f := id) hj₀
    have h2 : n ≤ dm i := hi2
    omega
  have hzero : (∑ j ∈ s, c j • DartLean.R_100082.evec.{u} j) i = 0 := hi1
  have := congrFun hzero (⟨j₀, hlt⟩ : Fin (dm i))
  rw [Finset.sum_apply, Finset.sum_apply] at this
  rw [Finset.sum_eq_single_of_mem j₀ hj₀ ?_] at this
  · simpa [DartLean.R_100082.evec] using this
  · intro b _ hb
    have : ((⟨j₀, hlt⟩ : Fin (dm i)) : ℕ) ≠ b := fun hc => hb hc.symm
    simp [DartLean.R_100082.evec, this]

theorem Srange_ne_top : Srange.{u} ≠ ⊤ := by
  intro h
  have hsurj : Function.Surjective (evqF.{u} : Uq.{u} → Mdual.{u}) := by
    intro φ
    have hmem : φ ∈ Srange.{u} := h ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy⟩
  have h1 : Module.rank Fld.{u} Mdual.{u} ≤ Module.rank Fld.{u} Uq.{u} :=
    LinearMap.rank_le_of_surjective evqF hsurj
  have h2 : Cardinal.aleph0 ≤ Module.rank Fld.{u} Uq.{u} :=
    LinearIndependent.aleph0_le_rank bvec_indep
  exact absurd h1 (not_le.mpr (_root_.rank_lt_rank_dual h2))

/-! ## The refutation -/

/-- `Mdual` has nonzero radical: its socle `range ev` sits inside every coatom. -/
theorem sInf_coatoms_ne_bot :
    sInf {N : Submodule R_100082.{u} Mdual.{u} | IsCoatom N} ≠ ⊥ := by
  intro h
  have hle : Srange.{u} ≤ sInf {N : Submodule R_100082.{u} Mdual.{u} | IsCoatom N} := by
    refine le_sInf ?_
    intro N hN
    refine Srange_le_of_ne_bot ?_
    rintro rfl
    rcases eq_or_ne Srange.{u} ⊥ with h1 | h1
    · exact Srange_ne_bot h1
    · exact Srange_ne_top (hN.2 Srange.{u} (lt_of_le_of_ne bot_le (Ne.symm h1)))
  rw [h, le_bot_iff] at hle
  exact Srange_ne_bot hle

theorem P_75_Fld : P_75.{u}.left Fld.{u} := by
  have hreg : IsVonNeumannRegular Fld.{u} := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨x⁻¹, by field_simp⟩
  exact fun M _ _ => sInf_coatoms_eq_bot_of_stronglyRegular hreg M

theorem P_75_Rg (i : Ix.{u}) : P_75.{u}.left (Rg.{u} i) :=
  MP_2_P_75 (dm i) (dm_pos i) P_75_Fld


/-! ## Not left FPF (refutes `MP_6 P_79`)

**Result.**  `MP_6` fails for `PROP_000079` ("finitely pseudo-Frobenius"): the family
`Rᵢ = Mat_{i+1}(𝔽₂)` consists of simple Artinian — hence FPF — rings, but `A = ∏ᵢ Mat_{i+1}(𝔽₂)`
is not left FPF.  This closes the `MP_6` wall recorded for `P_79`.

## The mathematics

The witness module is the "diagonal" product of the simple modules,

`W = ∏ᵢ 𝔽₂^{i+1}`,  an `A`-module coordinatewise by `a • v = (aᵢ *ᵥ vᵢ)ᵢ`.

* **`W` is cyclic** (`coef_smul_gen`).  Put `gen = (e₀)ᵢ`, the vector that is the first standard
  basis vector in every coordinate.  For any `x : W` the element `coef x = (xᵢ ⊗ e₀)ᵢ` of `A`
  (an outer product, i.e. the matrix whose only nonzero column is the first, equal to `xᵢ`)
  satisfies `coef x • gen = x`.  This is the coordinatewise version of "`𝔽₂^{n}` is a simple, hence
  cyclic, `Mat_n(𝔽₂)`-module", made *uniform in `i`* — which is exactly what makes `W` finitely
  generated over the **infinite** product.
* **`W` is faithful** (`faithful_Wv`): `a • evec n = b • evec n` for every `n : ℕ`, where
  `evec n` is the `n`-th standard basis vector in every coordinate of dimension `> n`, reads off
  `aᵢ r c = bᵢ r c` at `n = c`.
* **`W` is not a generator** (`not_P_79_left_R_100082`).  This is the whole point, and it is a rank count.
  Every `A`-linear functional `φ : W →ₗ[A] A` is *coordinatewise rank one*: by cyclicity
  `φ x = coef x * φ gen`, and `coef x` has rank ≤ 1 in every coordinate, so

  `φ x i = vecMulVec (x i) ρᵢ`  with `ρᵢ` depending only on `φ` (`hom_coord`).

  A generator would give finitely many functionals `g₁,…,g_m` and elements `v₁,…,v_m` with
  `∑ⱼ gⱼ(vⱼ) = 1`.  Reading that identity in coordinate `i` writes the identity matrix
  `I_{dm i}` as a sum of `m` rank-one matrices `vecMulVec (vⱼ i) ρⱼ`, so multiplying by an
  arbitrary `z : 𝔽₂^{dm i}` exhibits **every** `z` as an `𝔽₂`-combination of the `m` fixed vectors
  `vⱼ i`.  Since `m` is fixed while `dm i = i+1` is unbounded, taking `i = m` gives a surjection
  `𝔽₂^m ↠ 𝔽₂^{m+1}`, i.e. `2^{m+1} ≤ 2^m`.  Contradiction.

Note that no ultraproduct is needed: the failure is visible directly in the product, because the
*arity* `m` of the generator witness is a single natural number that has to work in every
coordinate at once.  (Contrast `MP_5_P_79`, which is true precisely because a *finite* product
lets the arity be padded to a uniform bound.)

## Where the hypotheses are used

* Each factor being **simple Artinian** (rather than just semisimple) is not needed; what is used
  is `MP_2_P_79` (`Mat_n` of an FPF ring is FPF, via the full-corner ascent) applied to the field
  `𝔽₂`, whose FPF-ness is `P_79_Fld` below.
* `𝔽₂` is a convenience only: any finite field would do, and finiteness is used only to replace a
  dimension count by `Fintype.card`.
-/

/-- The first basis index of the `i`-th coordinate. -/
def i0 (i : Ix.{u}) : Fin (dm i) := ⟨0, dm_pos i⟩

/-- The generator of `Wv`: the first standard basis vector in every coordinate. -/
def gen : Wv.{u} := fun i => Pi.single (i0 i) 1

theorem evec_coord (i : Ix.{u}) (c : Fin (dm i)) : evec.{u} (c : ℕ) i = Pi.single c 1 := by
  funext r
  simp [evec, Pi.single_apply, Fin.ext_iff]

/-! ## `Wv` is a cyclic, faithful `R_100082`-module -/

/-- `coef x` is the element of `R_100082` whose `i`-th matrix is the outer product `xᵢ ⊗ e₀`, i.e. has
first column `xᵢ` and all other columns zero. -/
def coef (x : Wv.{u}) : R_100082.{u} := fun i => Matrix.vecMulVec (x i) (gen i)

theorem vecMulVec_mulVec {n : ℕ} (w v z : Fin n → Fld.{u}) :
    Matrix.vecMulVec w v *ᵥ z = (v ⬝ᵥ z) • w := by
  funext r
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

theorem gen_dotProduct_gen (i : Ix.{u}) : gen.{u} i ⬝ᵥ gen.{u} i = 1 := by
  simp [gen]

theorem coef_smul_gen (x : Wv.{u}) : coef.{u} x • gen.{u} = x := by
  funext i
  rw [smul_apply, coef, vecMulVec_mulVec, gen_dotProduct_gen, one_smul]

theorem finite_Wv : Module.Finite R_100082.{u} Wv.{u} := by
  refine ⟨⟨{gen.{u}}, ?_⟩⟩
  rw [Finset.coe_singleton, eq_top_iff]
  intro x _
  rw [← coef_smul_gen x]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem faithful_Wv : FaithfulSMul R_100082.{u} Wv.{u} := by
  refine ⟨fun {a b} h => ?_⟩
  funext i r c
  have hi := congrFun (h (evec.{u} (c : ℕ))) i
  rw [smul_apply, smul_apply, evec_coord] at hi
  have := congrFun hi r
  simpa [Matrix.mulVec_single] using this

/-! ## Every functional `Wv →ₗ[R_100082] R_100082` is coordinatewise rank one -/

theorem vecMulVec_single_mul {n : ℕ} (w : Fin n → Fld.{u}) (j : Fin n)
    (B : Matrix (Fin n) (Fin n) Fld.{u}) :
    Matrix.vecMulVec w (Pi.single j 1) * B = Matrix.vecMulVec w (fun c => B j c) := by
  ext r c
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

/-- **The rank-one lemma.**  Any `R_100082`-linear functional on `Wv` is, in each coordinate `i`, the
outer product of `x i` with a *fixed* row vector `ρ` depending only on `φ` and `i`. -/
theorem hom_coord (φ : Wv.{u} →ₗ[R_100082.{u}] R_100082.{u}) (i : Ix.{u}) (x : Wv.{u}) :
    φ x i = Matrix.vecMulVec (x i) (fun c => (φ gen.{u}) i (i0 i) c) := by
  conv_lhs => rw [← coef_smul_gen x]
  rw [map_smul]
  change (coef.{u} x * φ gen.{u}) i = _
  rw [Pi.mul_apply, coef, gen, vecMulVec_single_mul]

/-! ## The refutation -/

/-- A field is FPF: a finitely generated faithful vector space is nonzero, so it has a basis
vector, and the corresponding coordinate functional hits `1`. -/
theorem P_79_Fld : P_79.{u}.left Fld.{u} := by
  intro M _ _ _ hfaith
  have hnt : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with hs | hn
    · exact absurd (hfaith.eq_of_smul_eq_smul (α := M) (fun m => Subsingleton.elim _ _))
        (zero_ne_one (α := Fld.{u}))
    · exact hn
  let b := Module.Basis.ofVectorSpace Fld.{u} M
  obtain ⟨idx⟩ := b.index_nonempty
  refine ⟨1, (b.coord idx) ∘ₗ LinearMap.proj 0, fun r => ⟨fun _ => r • b idx, ?_⟩⟩
  simp

theorem P_79_Rg (i : Ix.{u}) : P_79.{u}.left (Rg.{u} i) :=
  MP_2_P_79 (dm i) (dm_pos i) P_79_Fld.{u}


end R_100082

open R_100082 in
/-- **`R_100082` is not a left V ring**: the module `Mdual` has nonzero radical
(`sInf_coatoms_ne_bot`). -/
theorem not_P_75_left_R_100082 : ¬ P_75.{u}.left R_100082.{u} := fun h =>
  sInf_coatoms_ne_bot (h Mdual.{u})

open R_100082 in
/-- **The product `∏ᵢ Mat_{i+1}(𝔽₂)` is not left FPF.**  `Wv` is finitely generated and faithful
but not a generator: a generator witness of arity `m` would express every vector of `𝔽₂^{m+1}` as a
combination of `m` fixed vectors. -/
theorem not_P_79_left_R_100082 : ¬ P_79.{u}.left R_100082.{u} := by
  intro h
  obtain ⟨m, f, hf⟩ := h Wv.{u} finite_Wv.{u} faithful_Wv.{u}
  -- Trace form: functionals `g j` and elements `v j` with `∑ j, g j (v j) = 1`.
  obtain ⟨v, hv⟩ := hf 1
  set g : Fin m → (Wv.{u} →ₗ[R_100082.{u}] R_100082.{u}) :=
    fun j => f ∘ₗ LinearMap.single R_100082.{u} (fun _ : Fin m => Wv.{u}) j with hg
  have hsum : ∑ j, g j (v j) = 1 := by
    have : ∑ j, f (Pi.single j (v j)) = f (∑ j, Pi.single j (v j)) := (map_sum f _ _).symm
    simpa [hg, Finset.univ_sum_single, hv] using this
  -- Work in coordinate `i = m`, of dimension `m + 1`.
  set i : Ix.{u} := ULift.up m with hi
  have hdm : dm.{u} i = m + 1 := rfl
  set ρ : Fin m → Fin (dm.{u} i) → Fld.{u} := fun j c => (g j gen.{u}) i (i0 i) c with hρ
  have hone : (1 : Rg.{u} i) = ∑ j, Matrix.vecMulVec (v j i) (ρ j) := by
    have h1 := congrFun hsum i
    rw [Finset.sum_apply, Pi.one_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => hom_coord (g j) i (v j)
  -- Hence every `z : 𝔽₂^{m+1}` is a combination of the `m` vectors `v j i`.
  have hsurj : Function.Surjective (fun w : Fin m → Fld.{u} => ∑ j, w j • (v j i)) := by
    intro z
    refine ⟨fun j => ρ j ⬝ᵥ z, ?_⟩
    have : (1 : Rg.{u} i) *ᵥ z = (∑ j, Matrix.vecMulVec (v j i) (ρ j)) *ᵥ z := by rw [← hone]
    rw [Matrix.one_mulVec, Matrix.sum_mulVec] at this
    simp only [vecMulVec_mulVec] at this
    exact this.symm
  -- Cardinality contradiction.
  have hcard := Fintype.card_le_of_surjective _ hsurj
  have hF : Fintype.card Fld.{u} = 2 := by simp
  rw [Fintype.card_fun, Fintype.card_fun, hF, Fintype.card_fin, Fintype.card_fin, hdm] at hcard
  exact absurd hcard (by simpa using Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))

end DartLean
