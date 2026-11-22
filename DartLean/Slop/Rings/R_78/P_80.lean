module

public import DartLean.Slop.Rings.R_78.Def
public import DartLean.Slop.Rings.R_39.Rickart
public import DartLean.Slop.Rings.R_57.Properties
public import DartLean.RingProperties.P_80.Def

@[expose] public section

namespace DartLean

variable {prm : R_78.Param}

namespace R_78.Inj

open MulOpposite

/-! ### `S = Q/M` is an injective `Q`-module -/

theorem mk_smul (q : Q_78) (s : (S_78 prm)) : q • s = Ideal.Quotient.mk (I_39 prm) q * s := by
  rw [Algebra.smul_def]; rfl

/-- **Baer's criterion for `S = Q/M` over `Q`.**  `Q` is Boolean and `Q/M ≅ F₂`: a map `h : J → Q/M`
is either `0` (if `J ⊆ M`, since `h j = h (j·j) = [j]·h j`) or `j ↦ [j]·h e` for any `e ∈ J \ M`
(since `h ((1-e) j) = [1-e]·h j = 0`). -/
theorem baer_S : Module.Baer Q_78 (S_78 prm) := by
  intro J h
  by_cases hex : ∃ e ∈ J, e ∉ (I_39 prm)
  · obtain ⟨e, heJ, heM⟩ := hex
    have he1 : (Ideal.Quotient.mk (I_39 prm) e : (A_39 prm)) = 1 :=
      (A_39_eq_zero_or_one _).resolve_left fun h0 => heM ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    refine ⟨LinearMap.toSpanSingleton Q_78 (S_78 prm) (h ⟨e, heJ⟩), fun j hj => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← map_smul]
    have hsplit : (⟨j, hj⟩ : J) = j • ⟨e, heJ⟩ + (1 - e) • ⟨j, hj⟩ :=
      Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]; ring)
    rw [hsplit, map_add, map_smul (h) (1 - e), mk_smul, map_sub, map_one, he1, sub_self,
      zero_mul, add_zero]
  · push Not at hex
    refine ⟨0, fun j hj => ?_⟩
    have hsq : (⟨j, hj⟩ : J) = j • ⟨j, hj⟩ :=
      Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; rw [Q_78_sq])
    rw [LinearMap.zero_apply, hsq, map_smul, mk_smul,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hex j hj), zero_mul]

/-- `ann_Q(M) = 0`: `M = I_39` is essential in `Q`, and `Q` is Boolean. -/
theorem eq_zero_of_I_39_mul {x : Q_78} (h : ∀ q ∈ (I_39 prm), q * x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨b, hb0, hbI⟩ := (I_39_isEssential_elementwise prm) x hx
  have h1 : (x * b) * x = 0 := h _ hbI
  refine hb0 ?_
  calc x * b = (x * x) * b := by rw [Q_78_sq]
    _ = (x * b) * x := by ring
    _ = 0 := h1

/-! ### Matrix bookkeeping in `R_78` -/

/-- The unital section `Q → R_78`, `q ↦ [[q, 0], [0, q mod M]]`. -/
noncomputable def sQ (prm : R_78.Param) (q : Q_78) : (R_78 prm) := mk78 q (Ideal.Quotient.mk (I_39 prm) q) 0

/-- The first column `[[a, n], [0, 0]]`, indexed by `(a, n) ∈ Q × S`. -/
noncomputable def emb (prm : R_78.Param) (p : Q_78 × (S_78 prm)) : (R_78 prm) := mk78 p.1 0 (R_78N.of p.2)

theorem emb_add (p p' : Q_78 × (S_78 prm)) : emb prm (p + p') = emb prm p + emb prm p' := by
  rw [emb, emb, emb, mk78_add, add_zero]; rfl

theorem emb_zero : emb prm 0 = 0 := mk78_zero

theorem sQ_mul_emb (q : Q_78) (p : Q_78 × (S_78 prm)) : sQ prm q * emb prm p = emb prm (q • p) := by
  rw [sQ, emb, emb, mk78_mul_mk78, mul_zero, smul_zero, add_zero]; rfl

theorem e78_mul (y : (R_78 prm)) : (e78 prm) * y = mk78 y.fst.1 0 y.snd.val := by
  rw [e78, R_78_mul]; simp

theorem f78_mul (y : (R_78 prm)) : (f78 prm) * y = mk78 0 y.fst.2 0 := by
  rw [f78, R_78_mul]; simp

theorem o78_mul (y : (R_78 prm)) : (o78 prm) * y = mk78 0 0 (op y.fst.2 • (n78 prm)) := by
  rw [o78, R_78_mul]; simp

/-! ### Baer's criterion for `R_78` -/

section Baer

variable (I : Ideal (R_78 prm)) (g : I →ₗ[R_78 prm] (R_78 prm))

/-- The first-column part of `I`, as a `Q`-submodule of `Q × S`. -/
noncomputable def subA : Submodule Q_78 (Q_78 × (S_78 prm)) where
  carrier := {p | emb prm p ∈ I}
  add_mem' {p p'} hp hp' := by
    simp only [Set.mem_ofPred_eq] at *
    rw [emb_add]; exact I.add_mem hp hp'
  zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [emb_zero]; exact I.zero_mem
  smul_mem' q p hp := by
    simp only [Set.mem_ofPred_eq] at *
    rw [← sQ_mul_emb q p]; exact I.mul_mem_left _ hp

/-- `g` on the first column, read as a `Q`-linear map into `Q × S`. -/
noncomputable def psi : subA I →ₗ[Q_78] Q_78 × (S_78 prm) where
  toFun p := ((g ⟨emb prm p.val, p.property⟩).fst.1, R_78N.val (g ⟨emb prm p.val, p.property⟩).snd.val)
  map_add' p p' := by
    have : (⟨emb prm (p + p').val, (p + p').property⟩ : I) = ⟨emb prm p.val, p.property⟩ + ⟨emb prm p'.val, p'.property⟩ :=
      Subtype.ext (emb_add _ _)
    rw [this, map_add]
    rfl
  map_smul' q p := by
    have : (⟨emb prm (q • p).val, (q • p).property⟩ : I) = sQ prm q • ⟨emb prm p.val, p.property⟩ :=
      Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; exact (sQ_mul_emb (prm := prm) q p).symm)
    rw [this, map_smul, smul_eq_mul, sQ, R_78_mul]
    simp only [mk78_fst, mk78_snd_val, smul_zero, add_zero, RingHom.id_apply, Prod.smul_mk,
      smul_eq_mul]
    rfl

end Baer

end R_78.Inj

open R_78.Inj MulOpposite in
/-- **`RING_000078` is left self-injective** (`PROP_000080`, `has_on_left = true`; Faith & Page,
*FPF Ring Theory*, §5.4).

Proof by Baer's criterion.  Let `g : I → R` be left `R`-linear on a left ideal `I`.  Using the
idempotents `e = [[1,0],[0,0]]`, `f = [[0,0],[0,1]]`, every `x = [[a,n],[0,b]] ∈ I` splits as
`ex + fx` with `ex = [[a,n],[0,0]] ∈ I` and `fx = [[0,0],[0,b]] ∈ I`.
* On the first column, `g` is a `Q`-linear map `ψ` from a `Q`-submodule of `Q × S` to `Q × S`
  (`psi`).  `Q = ∏F₂` is self-injective (`P_80_left_R_57`) and `S = Q/M` is `Q`-injective
  (`baer_S`), so both components of `ψ` extend to all of `Q × S`.  The extension's `S → Q` part
  vanishes because `Hom_Q(Q/M, Q) = ann_Q(M) = 0` (`M` essential, `Q` reduced), and its `S → S`
  part is multiplication by some `β ∈ D = Q/M`.
* `D = Q/M ≅ F₂`, so `b ∈ {0, 1}`; if `b = 1` then `f ∈ I`, `o = [[0,1],[0,0]] = of ∈ I`, and
  `g(f) = [[0,0],[0,β]]` with the *same* `β`, read off from `g(o) = o·g(f)`.
Hence `g` is right multiplication by `r = [[α, ν], [0, β]]`. -/
@[dart_ring_property]
theorem P_80_left_R_78 (prm : R_78.Param) : P_80.left (R_78 prm) := by
  have hQ : Module.Baer Q_78 Q_78 := Module.Baer.of_injective P_80_left_R_57
  refine Module.Baer.injective fun I g => ?_
  obtain ⟨Ψ₁, hΨ₁⟩ := hQ.extension_property (subA I).subtype Subtype.val_injective
    (LinearMap.fst Q_78 Q_78 (S_78 prm) ∘ₗ psi I g)
  obtain ⟨Ψ₂, hΨ₂⟩ := baer_S.extension_property (subA I).subtype Subtype.val_injective
    (LinearMap.snd Q_78 Q_78 (S_78 prm) ∘ₗ psi I g)
  have hΨ₁' : ∀ p (hp : emb prm p ∈ I), Ψ₁ p = (g ⟨emb prm p, hp⟩).fst.1 := fun p hp =>
    LinearMap.congr_fun hΨ₁ ⟨p, hp⟩
  have hΨ₂' : ∀ p (hp : emb prm p ∈ I), Ψ₂ p = R_78N.val (g ⟨emb prm p, hp⟩).snd.val := fun p hp =>
    LinearMap.congr_fun hΨ₂ ⟨p, hp⟩
  have hq01 : ∀ q : Q_78, ((0 : Q_78), Ideal.Quotient.mk (I_39 prm) q) = q • ((0 : Q_78), (1 : (S_78 prm))) := by
    intro q; ext <;> simp [mk_smul]
  have hΨ₁0 : ∀ n : (S_78 prm), Ψ₁ (0, n) = 0 := by
    have h01 : Ψ₁ (0, 1) = 0 := eq_zero_of_I_39_mul fun m hm => by
      rw [← smul_eq_mul, ← map_smul, ← hq01, (Ideal.Quotient.eq_zero_iff_mem).mpr hm]
      exact map_zero Ψ₁
    intro n
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective n
    rw [hq01, map_smul, h01, smul_zero]
  have hΨ₂n : ∀ n : (S_78 prm), Ψ₂ (0, n) = n * Ψ₂ (0, 1) := by
    intro n
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective n
    rw [hq01, map_smul, mk_smul]
  have hsplit : ∀ (a : Q_78) (n : (S_78 prm)), ((a, n) : Q_78 × (S_78 prm)) = a • (1, 0) + (0, n) := by
    intro a n; ext <;> simp
  set α := Ψ₁ (1, 0) with hα
  set ν := Ψ₂ (1, 0) with hν
  set β := Ψ₂ (0, 1) with hβ
  have hΨ₁a : ∀ a n, Ψ₁ (a, n) = a * α := by
    intro a n; rw [hsplit, map_add, map_smul, hΨ₁0, add_zero, smul_eq_mul]
  have hΨ₂a : ∀ a n, Ψ₂ (a, n) = Ideal.Quotient.mk (I_39 prm) a * ν + n * β := by
    intro a n; rw [hsplit, map_add, map_smul, hΨ₂n, mk_smul]
  have hcol : ∀ (a : Q_78) (n : (S_78 prm)) (h : emb prm (a, n) ∈ I),
      g ⟨emb prm (a, n), h⟩ = mk78 (a * α) 0 (R_78N.of (Ideal.Quotient.mk (I_39 prm) a * ν + n * β)) := by
    intro a n h
    have he : g ⟨emb prm (a, n), h⟩ = (e78 prm) * g ⟨emb prm (a, n), h⟩ := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      apply Subtype.ext
      change emb prm (a, n) = (e78 prm) * emb prm (a, n)
      rw [e78_mul, emb]; simp
    rw [he, e78_mul, ← hΨ₁a a n, hΨ₁' _ h, ← hΨ₂a a n, hΨ₂' _ h]
    rfl
  refine ⟨LinearMap.toSpanSingleton (R_78 prm) (R_78 prm) (mk78 α β (R_78N.of ν)), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hxe : emb prm (x.fst.1, R_78N.val x.snd.val) = (e78 prm) * x := by
    rw [e78_mul, emb]; rfl
  have hemb : emb prm (x.fst.1, R_78N.val x.snd.val) ∈ I := hxe ▸ I.mul_mem_left _ hx
  have hn : ∀ n : (R_78N prm), R_78N.of (Ideal.Quotient.mk (I_39 prm) x.fst.1 * ν + R_78N.val n * β) =
      x.fst.1 • R_78N.of ν + op β • n := by
    intro n
    apply R_78N_val_inj
    rw [R_78N_val_add, R_78N_val_smul, R_78N_val_op_smul]
    simp only [R_78N.val_of]
    ring
  have hxr : x * mk78 α β (R_78N.of ν) =
      mk78 (x.fst.1 * α) (x.fst.2 * β) (x.fst.1 • R_78N.of ν + op β • x.snd.val) := by
    rw [R_78_mul]; simp
  rcases A_39_eq_zero_or_one x.fst.2 with hb | hb
  · have hx' : x = emb prm (x.fst.1, R_78N.val x.snd.val) := by
      conv_lhs => rw [← mk78_fst_snd x]
      rw [emb, hb]; rfl
    have : (⟨x, hx⟩ : I) = ⟨_, hemb⟩ := Subtype.ext hx'
    rw [this, hcol, hn, hxr, hb, zero_mul]
  · -- `f ∈ I`, `o ∈ I`
    have hf : (f78 prm) ∈ I := by
      have : (f78 prm) * x = (f78 prm) := by rw [f78_mul, hb]; rfl
      exact this ▸ I.mul_mem_left _ hx
    have ho : emb prm (0, 1) ∈ I := by
      have : (o78 prm) * (f78 prm) = emb prm (0, 1) := by
        rw [o78_mul, f78, mk78_fst, emb]
        simp only [op_one, one_smul]
        rfl
      exact this ▸ I.mul_mem_left _ hf
    set y := g ⟨(f78 prm), hf⟩ with hy
    have hgf : y = mk78 0 y.fst.2 0 := by
      rw [← f78_mul, hy, ← smul_eq_mul, ← map_smul]
      congr 1
    have hgo : g ⟨emb prm (0, 1), ho⟩ = (o78 prm) * y := by
      rw [hy, ← smul_eq_mul, ← map_smul]
      congr 1
    have hy2 : y.fst.2 = β := by
      rw [hcol, o78_mul] at hgo
      have := congrArg (fun z : (R_78 prm) => R_78N.val z.snd.val) hgo
      simp only [mk78_snd_val, R_78N.val_of, R_78N_val_op_smul, n78_val] at this
      simpa using this.symm
    have hx' : x = emb prm (x.fst.1, R_78N.val x.snd.val) + (f78 prm) := by
      conv_lhs => rw [← mk78_fst_snd x]
      rw [emb, f78, mk78_add, hb]
      simp
    have : (⟨x, hx⟩ : I) = ⟨_, hemb⟩ + ⟨(f78 prm), hf⟩ := Subtype.ext hx'
    rw [this, map_add, hcol, ← hy, hgf, hy2, mk78_add, hn, hxr, hb, one_mul]
    simp

end DartLean
