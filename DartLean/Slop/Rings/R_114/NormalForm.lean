module

public import DartLean.Slop.Rings.R_114.NormalData
public import DartLean.Slop.Rings.R_114.Properties
public import DartLean.Slop.Rings.R_114.Truncation

@[expose] public section

namespace DartLean

/-! # The normal form of `RING_000114`: a basis of `310` words

`R_114 = 𝔽₂⟨a₀,a₁,a₂,b₀,b₁,b₂,c⟩ / I` has the `310` *normal words* of `NormalData.lean`
(`normalList`) as an `𝔽₂`-basis, so `|R_114| = 2 ^ 310`.

* **Upper bound (`span_eq_top`).**  The span `S` of the normal words is closed under left
  multiplication by each generator: `gᵢ · v` (`v` normal) is either normal, of length `4` (hence
  `0`, `A⁴ = 0`), or a non-normal word of length `≤ 3`, which the kernel-checked certificates of
  `certList` rewrite as a sum of normal words using instances of the defining relators.
* **Lower bound (`Ψ_surjective`).**  `R_114` acts on `DartLean.R_114.W.V = List (Fin 7) → 𝔽₂` through the "pull"
  table `preC` (the transpose of left multiplication on the normal basis).  That the defining
  relators act as `0` is again a finite kernel check (`rel2_ok`, `s_ok`), except for the two infinite
  families `aᵢ r bⱼ` (`r ∈ A`), handled by the *derivation lemma* `rhoFree_deriv` (on words of
  length `≤ 2`, `r` acts through its linear part), and the quartic family (`A` raises the
  vanishing order).  Applying an element to `δ_[]` reads off its coordinates; the normal word `w`
  goes to `δ_w`.

Indices: `0,1,2 = a₀,a₁,a₂`, `3,4,5 = b₀,b₁,b₂`, `6 = c`. -/

namespace R_114.N

open R_114

/-! ### Codes -/

theorem decF_enc : ∀ (w : List (Fin 7)) (k : ℕ), w.length ≤ k → decF k (enc w) = w
  | [], k, _ => by cases k <;> simp [decF, enc]
  | i :: w, k, h => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at h; omega⟩
    have hi := i.isLt
    have hne : (i.val + 1) + 8 * enc w ≠ 0 := by omega
    simp only [enc, decF, hne, ite_false, List.cons.injEq]
    refine ⟨Fin.ext ?_, ?_⟩
    · simp only
      omega
    · rw [show ((i.val + 1) + 8 * enc w) / 8 = enc w by omega]
      exact decF_enc w k (by simp at h; omega)

theorem dec_enc (w : List (Fin 7)) (h : w.length ≤ 8) : dec (enc w) = w := decF_enc w 8 h

theorem enc_injective : Function.Injective enc := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ h; cases w₂ with
    | nil => rfl
    | cons j w => simp [enc] at h; omega
  | cons i w ih =>
    intro w₂ h
    cases w₂ with
    | nil => simp [enc] at h
    | cons j w' =>
      simp only [enc] at h
      have hi := i.isLt
      have hj := j.isLt
      have h1 : i = j := Fin.ext (by omega)
      have h2 : enc w = enc w' := by omega
      rw [h1, ih h2]

/-! ### Kernel-friendly versions of the checkers

The tables of `NormalData.lean` are checked by `decide +kernel`; these equivalent versions avoid
rescanning `extraList` at every code and use `Nat`/`Bool` primitives directly. -/

/-- The bitmask with bit `c` set for each `c ∈ l`. -/
private def orMask : List ℕ → ℕ
  | [] => 0
  | c :: l => orMask l ||| (1 <<< c)

private theorem testBit_orMask {l : List ℕ} {c : ℕ} : (orMask l).testBit c = true ↔ c ∈ l := by
  induction l with
  | nil => simp [orMask]
  | cons a l ih =>
    simp only [orMask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    tauto

/-- For `i < 7`, bit `c` of `extraKeyMask i` is set iff some entry of `extraList` has key `(i, c)`. -/
private def extraKeyMask : ℕ → ℕ
  | 0 => 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089792
  | 1 => 1598335257761788044735381262561895490739572052989356501729846213169427162727496398424646644601118695734780548243511004397900709074490774038402564096
  | 2 => 1230718148476576794357431496048406197643824002629852697412468909278820007969880368981460557950145427467167407215394156579646410437805447876172704645120
  | _ => 0

private theorem extraKeyMask_eq : ∀ i < 7,
    extraKeyMask i = orMask ((extraList.filter fun e => e.1 == i).map fun e => e.2.1) := by
  decide +kernel

/-- `extraC`, skipping the table scan off its support. -/
private def extraCF (i c : ℕ) : List ℕ := if (extraKeyMask i).testBit c then extraC i c else []

private theorem extraCF_eq {i : ℕ} (hi : i < 7) (c : ℕ) : extraCF i c = extraC i c := by
  unfold extraCF
  split_ifs with h
  · rfl
  · rw [extraKeyMask_eq i hi, testBit_orMask] at h
    symm
    unfold extraC
    rw [List.flatMap_eq_nil_iff]
    intro e he
    rw [List.mem_filter] at he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact absurd (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he.1, by simp [he.2.1]⟩, he.2.2⟩) h

/-- `preC` with `Bool`/`Nat` primitives, cheaper for the kernel. -/
private def preCF (i : Fin 7) (c : ℕ) : List ℕ :=
  bif isNormalC c then (bif Nat.beq (c % 8) (i.val + 1) then [c / 8] else []) ++ extraCF i.val c
  else []

private theorem preCF_eq : preCF = preC := by
  funext i c
  simp only [preCF, preC, extraCF_eq i.isLt, cond_eq_ite, Nat.beq_eq]

/-- `pathsC` via `preCF`. -/
private def pathsCF : List (Fin 7) → ℕ → List ℕ
  | [], c => [c]
  | i :: w, c => (preCF i c).flatMap (pathsCF w)

private theorem pathsCF_eq : pathsCF = pathsC := by
  funext w c
  induction w generalizing c with
  | nil => rfl
  | cons i w ih => simp only [pathsCF, pathsC, preCF_eq]; exact congrArg (List.flatMap · _) (funext ih)

/-- `maskC` with `Nat` primitives. -/
private def maskCF : List ℕ → ℕ
  | [] => 0
  | c :: l => Nat.xor (maskCF l) (Nat.shiftLeft 1 c)

private theorem maskCF_eq : maskCF = maskC := by
  funext l
  induction l with
  | nil => rfl
  | cons c l ih => simp only [maskCF, maskC, ih]; rfl

/-- The per-code test of `relCheck`, taking the list of paths once. -/
private def chkL (L : List ℕ) : Bool := Nat.beq (maskCF L) 0 && L.all (Nat.blt · 512)

/-- `relCheck` via `pathsCF`/`maskCF`. -/
private def relCheckF (P : List (List (Fin 7))) : Bool :=
  P.all (fun w => !w.isEmpty) && normalList.all fun c => chkL (P.flatMap fun w => pathsCF w c)

private theorem relCheckF_eq : relCheckF = relCheck := by
  funext P
  simp only [relCheckF, chkL, relCheck, pathsCF_eq, maskCF_eq]
  rfl

/-! ### Facts extracted from the checks -/

theorem checkPre_spec : ∀ c ∈ normalList,
    isNormalC c = true ∧ enc (dec c) = c ∧ (dec c).length ≤ 3 ∧ (c = 0 ∨ isNormalC (c / 8) = true) ∧
      ∀ i : Fin 7, ∀ v ∈ preC i c, isNormalC v = true ∧ enc (dec v) = v ∧
        (dec v).length + 1 = (dec c).length := by
  rw [← preCF_eq]
  decide +kernel

private theorem normalMask_eq : normalMask = orMask normalList := by decide +kernel

theorem normal_lt_spec : ∀ c < 512, isNormalC c = true → c ∈ normalList := fun c _ h => by
  rwa [isNormalC, normalMask_eq, testBit_orMask] at h

theorem normalMask_shift : normalMask >>> 512 = 0 := by decide +kernel

theorem mem_normalList {c : ℕ} (h : isNormalC c = true) : c ∈ normalList := by
  by_cases hc : c < 512
  · exact normal_lt_spec c hc h
  · exfalso
    have : normalMask.testBit c = false := by
      have h3 := Nat.testBit_shiftRight (x := normalMask) (i := 512) (j := c - 512)
      rw [normalMask_shift, show 512 + (c - 512) = c by omega] at h3
      rw [← h3]
      simp
    simp only [isNormalC] at h
    rw [this] at h
    cases h

/-- A normal word has length `≤ 3`, and decodes back. -/
theorem normal_word {u : List (Fin 7)} (h : isNormalC (enc u) = true) :
    enc u ∈ normalList ∧ u.length ≤ 3 ∧ dec (enc u) = u := by
  have hm := mem_normalList h
  obtain ⟨-, h2, h3, -⟩ := checkPre_spec _ hm
  have hu : dec (enc u) = u := enc_injective h2
  exact ⟨hm, hu ▸ h3, hu⟩

theorem preC_of_not_normal {i : Fin 7} {c : ℕ} (h : isNormalC c = false) : preC i c = [] := by
  simp [preC, h]

theorem normal_of_mem_preC {i : Fin 7} {c v : ℕ} (hv : v ∈ preC i c) : isNormalC c = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  rw [preC_of_not_normal h] at hv
  simp at hv

/-! ### Parity masks -/

theorem ite_xor {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (a b : Bool) (x : M) :
    (if (a ^^ b) = true then x else 0) = (if a = true then x else 0) + (if b = true then x else 0) := by
  cases a <;> cases b <;> simp [h2]

theorem sum_eq_maskSum {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (F : ℕ → M) :
    ∀ L : List ℕ, (∀ c ∈ L, c < 512) →
      (L.map F).sum = ∑ j ∈ Finset.range 512, if (maskC L).testBit j = true then F j else 0
  | [], _ => by simp [maskC]
  | c :: L, hL => by
    have hc : c < 512 := hL c (by simp)
    rw [List.map_cons, List.sum_cons, sum_eq_maskSum h2 F L (fun c' hc' => hL c' (by simp [hc']))]
    simp only [maskC, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [ite_xor h2, Finset.sum_add_distrib]
    simp only [decide_eq_true_eq]
    rw [Finset.sum_ite_eq, add_comm]
    simp only [Finset.mem_range, hc, ↓reduceIte]

theorem sum_eq_zero_of_maskC {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (F : ℕ → M)
    (L : List ℕ) (hL : ∀ c ∈ L, c < 512) (hm : maskC L = 0) : (L.map F).sum = 0 := by
  rw [sum_eq_maskSum h2 F L hL, hm]
  simp

theorem sum_eq_of_maskC {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (F : ℕ → M)
    (L L' : List ℕ) (hL : ∀ c ∈ L, c < 512) (hL' : ∀ c ∈ L', c < 512) (hm : maskC L = maskC L') :
    (L.map F).sum = (L'.map F).sum := by
  rw [sum_eq_maskSum h2 F L hL, sum_eq_maskSum h2 F L' hL', hm]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-! ### The pull representation -/

/-- The action of the generator `gᵢ`. -/
def act (i : Fin 7) : DartLean.R_114.W.V →ₗ[ZMod 2] DartLean.R_114.W.V where
  toFun f u := ((preC i (enc u)).map fun v => f (dec v)).sum
  map_add' f g := by
    funext u
    simp [List.sum_map_add]
  map_smul' r f := by
    funext u
    simp [List.sum_map_mul_left]

theorem act_apply (i : Fin 7) (f : DartLean.R_114.W.V) (u : List (Fin 7)) :
    act i f u = ((preC i (enc u)).map fun v => f (dec v)).sum := rfl

theorem act_of_not_normal (i : Fin 7) (f : DartLean.R_114.W.V) {u : List (Fin 7)} (hu : isNormalC (enc u) = false) :
    act i f u = 0 := by
  rw [act_apply, preC_of_not_normal hu]
  rfl

/-- `act i f u` only depends on `f` at words of length `|u| - 1`. -/
theorem act_congr (i : Fin 7) {f g : DartLean.R_114.W.V} {u : List (Fin 7)}
    (h : ∀ s : List (Fin 7), s.length + 1 = u.length → f s = g s) : act i f u = act i g u := by
  rw [act_apply, act_apply]
  congr 1
  refine List.map_congr_left fun v hv => h _ ?_
  have hn := normal_of_mem_preC hv
  obtain ⟨hm, -, hdec⟩ := normal_word hn
  have := ((checkPre_spec _ hm).2.2.2.2 i v hv).2.2
  rwa [hdec] at this

theorem act_eq_zero (i : Fin 7) {f : DartLean.R_114.W.V} {u : List (Fin 7)}
    (h : ∀ s : List (Fin 7), s.length + 1 = u.length → f s = 0) : act i f u = 0 := by
  rw [act_congr i (g := 0) h, map_zero]
  rfl

/-- The representation of the free algebra. -/
noncomputable def rhoFree : R_114Free →ₐ[ZMod 2] Module.End (ZMod 2) DartLean.R_114.W.V :=
  FreeAlgebra.lift (ZMod 2) act

@[simp] theorem rhoFree_ι (i : Fin 7) : rhoFree (FreeAlgebra.ι (ZMod 2) i) = act i := by
  simp [rhoFree, FreeAlgebra.lift_ι_apply]

theorem rhoFree_algebraMap (r : ZMod 2) (f : DartLean.R_114.W.V) (u : List (Fin 7)) :
    rhoFree (algebraMap (ZMod 2) R_114Free r) f u = r * f u := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]
  rfl

/-- Off the normal words, everything acts through the augmentation. -/
theorem rhoFree_of_not_normal (x : R_114Free) (f : DartLean.R_114.W.V) {u : List (Fin 7)}
    (hu : isNormalC (enc u) = false) : rhoFree x f u = epsFree x * f u := by
  induction x using FreeAlgebra.induction generalizing f with
  | grade0 r => rw [rhoFree_algebraMap]; simp [epsFree]
  | grade1 i => rw [rhoFree_ι, act_of_not_normal i f hu, epsFree_ι, zero_mul]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, map_add, add_mul]
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, hx, hy, map_mul, mul_assoc]

/-- Vanishing below a length is preserved. -/
theorem rhoFree_vanish (x : R_114Free) {n : ℕ} {f : DartLean.R_114.W.V}
    (hf : ∀ t : List (Fin 7), t.length < n → f t = 0) :
    ∀ t : List (Fin 7), t.length < n → rhoFree x f t = 0 := by
  induction x using FreeAlgebra.induction generalizing f with
  | grade0 r => intro t ht; rw [rhoFree_algebraMap, hf t ht, mul_zero]
  | grade1 i =>
      intro t ht
      rw [rhoFree_ι]
      exact act_eq_zero i fun s hs => hf s (by omega)
  | add x y hx hy =>
      intro t ht
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hx hf t ht, hy hf t ht, add_zero]
  | mul x y hx hy =>
      intro t ht
      rw [map_mul, mul_apply_eq_comp]
      exact hx (hy hf) t ht

/-- **The derivation lemma.**  On a word `u`, if `f` vanishes on words of length `≤ |u| - 2`,
then `x` acts as `ε(x) + ∑ (linear coefficients of x) · gᵢ`. -/
theorem rhoFree_deriv (x : R_114Free) :
    ∀ (f : DartLean.R_114.W.V) (u : List (Fin 7)), (∀ t : List (Fin 7), t.length + 2 ≤ u.length → f t = 0) →
      rhoFree x f u = epsFree x * f u + ∑ g, (R_114T.thetaFree x).lin g * act g f u := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      intro f u _
      rw [rhoFree_algebraMap, AlgHom.commutes]
      simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
      intro f u _
      rw [rhoFree_ι, epsFree_ι, zero_mul, zero_add, R_114T.thetaFree_ι]
      simp [R_114T.genB]
  | add x y hx hy =>
      intro f u hf
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hx f u hf, hy f u hf, map_add, map_add]
      simp only [R_114T.BB.add_lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  | mul x y hx hy =>
      intro f u hf
      rw [map_mul, mul_apply_eq_comp]
      have hf' : ∀ t : List (Fin 7), t.length + 2 ≤ u.length → rhoFree y f t = 0 := by
        intro t ht
        exact rhoFree_vanish y (n := u.length - 1) (fun s hs => hf s (by omega)) t (by omega)
      rw [hx _ u hf', hy f u hf]
      have hact : ∀ g, act g (rhoFree y f) u = epsFree y * act g f u := by
        intro g
        rw [show epsFree y * act g f u = act g (epsFree y • f) u by rw [LinearMap.map_smul]; rfl]
        refine act_congr g fun s hs => ?_
        rw [hy f s (fun t ht => hf t (by omega))]
        have : ∀ h, act h f s = 0 := fun h => act_eq_zero h fun r hr => hf r (by omega)
        simp [this]
      simp only [hact, map_mul, R_114T.BB.mul_lin, ← R_114T.lam_thetaFree]
      simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      have h1 : ∑ i, (R_114T.thetaFree x).lam * ((R_114T.thetaFree y).lin i * act i f u) =
          ∑ i, (R_114T.thetaFree x).lam * (R_114T.thetaFree y).lin i * act i f u :=
        Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, (R_114T.thetaFree x).lin i * ((R_114T.thetaFree y).lam * act i f u) =
          ∑ i, (R_114T.thetaFree y).lam * (R_114T.thetaFree x).lin i * act i f u :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      ring

theorem sum_flatMap_map {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → List ℕ)
    (F : ℕ → M) : ((l.flatMap g).map F).sum = (l.map fun a => ((g a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem listSum_apply_apply (L : List (Module.End (ZMod 2) DartLean.R_114.W.V)) (f : DartLean.R_114.W.V) (u : List (Fin 7)) :
    L.sum f u = (L.map fun φ => φ f u).sum := by
  induction L with
  | nil => simp
  | cons φ L ih => simp [ih]

/-- A word of the free algebra. -/
noncomputable def fw (w : List (Fin 7)) : R_114Free := (w.map (FreeAlgebra.ι (ZMod 2))).prod

@[simp] theorem fw_nil : fw [] = 1 := rfl

theorem fw_cons (i : Fin 7) (w : List (Fin 7)) : fw (i :: w) = FreeAlgebra.ι (ZMod 2) i * fw w := by
  simp [fw]

/-- **Words act through `pathsC`** (on normal words). -/
theorem rhoFree_fw (w : List (Fin 7)) : ∀ (f : DartLean.R_114.W.V) (u : List (Fin 7)), isNormalC (enc u) = true →
    rhoFree (fw w) f u = ((pathsC w (enc u)).map fun t => f (dec t)).sum := by
  induction w with
  | nil =>
      intro f u hu
      simp [pathsC, (normal_word hu).2.2]
  | cons i w ih =>
      intro f u hu
      rw [fw_cons, map_mul, mul_apply_eq_comp, rhoFree_ι, act_apply, pathsC, sum_flatMap_map]
      congr 1
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨hn, he, -⟩ := (checkPre_spec _ (normal_word hu).1).2.2.2.2 i v hv
      rw [ih f (dec v) (by rw [he]; exact hn), he]

/-- A nonempty word acts as `0` off the normal words. -/
theorem rhoFree_fw_of_not_normal {w : List (Fin 7)} (hw : w ≠ []) (f : DartLean.R_114.W.V) {u : List (Fin 7)}
    (hu : isNormalC (enc u) = false) : rhoFree (fw w) f u = 0 := by
  rw [rhoFree_of_not_normal _ f hu]
  obtain ⟨i, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [fw_cons, epsFree_ι]

theorem relCheck_spec {P : List (List (Fin 7))} (h : relCheck P = true) :
    (∀ w ∈ P, w ≠ []) ∧ ∀ c ∈ normalList, maskC (P.flatMap fun w => pathsC w c) = 0 ∧
      ∀ t ∈ P.flatMap (fun w => pathsC w c), t < 512 := by
  simp only [relCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, fun c hc => ⟨(h.2 c hc).1, (h.2 c hc).2⟩⟩

/-- **A checked list of words acts as `0`.** -/
theorem rhoFree_sum_eq_zero {P : List (List (Fin 7))} (h : relCheck P = true) :
    rhoFree (P.map fw).sum = 0 := by
  obtain ⟨hne, hP⟩ := relCheck_spec h
  refine LinearMap.ext fun f => funext fun u => ?_
  rw [map_list_sum, List.map_map, LinearMap.zero_apply, Pi.zero_apply, listSum_apply_apply,
    List.map_map]
  cases hu : isNormalC (enc u) with
  | false =>
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact rhoFree_fw_of_not_normal (hne w hw) f hu
  | true =>
      have e : (P.map ((fun φ : Module.End (ZMod 2) DartLean.R_114.W.V => φ f u) ∘ ⇑rhoFree ∘ fw)) =
          P.map fun w => ((pathsC w (enc u)).map fun t => f (dec t)).sum :=
        List.map_congr_left fun w _ => rhoFree_fw w f u hu
      rw [e, ← sum_flatMap_map]
      obtain ⟨h1, h2⟩ := hP _ (normal_word hu).1
      exact sum_eq_zero_of_maskC zmod2_add_self _ _ h2 h1

theorem rel2_ok : ∀ k : Fin 5, relCheck (rel2P k) = true := by
  rw [← relCheckF_eq]
  decide +kernel

theorem s_ok : ∀ g : Fin 7, relCheck (Inst.s0 g).poly = true ∧ relCheck (Inst.s2 g).poly = true ∧
    relCheck (Inst.s1 g).poly = true := by
  rw [← relCheckF_eq]
  decide +kernel

/-- **The sandwich lemma**: `gᵢ r gⱼ` acts through the linear part of `r ∈ A`. -/
theorem rhoFree_sandwich (i j : Fin 7) {r : R_114Free} (hr : epsFree r = 0) (f : DartLean.R_114.W.V)
    (u : List (Fin 7)) :
    rhoFree (FreeAlgebra.ι (ZMod 2) i * r * FreeAlgebra.ι (ZMod 2) j) f u =
      ∑ g, (R_114T.thetaFree r).lin g * rhoFree (fw [i, g, j]) f u := by
  simp only [fw_cons, fw_nil, mul_one, map_mul, mul_apply_eq_comp, rhoFree_ι]
  cases hu : isNormalC (enc u) with
  | false => simp [act_of_not_normal _ _ hu]
  | true =>
      have hlen := (normal_word hu).2.1
      have key : act i (rhoFree r (act j f)) u =
          act i (∑ g, (R_114T.thetaFree r).lin g • act g (act j f)) u := by
        refine act_congr i fun s hs => ?_
        rw [rhoFree_deriv r (act j f) s (fun t ht => act_eq_zero j fun q hq => by omega), hr,
          zero_mul, zero_add]
        simp [Finset.sum_apply]
      rw [key, map_sum]
      simp [Finset.sum_apply]

/-- Off-length locality. -/
theorem rhoFree_local (x : R_114Free) (f : DartLean.R_114.W.V) (u : List (Fin 7))
    (hf : ∀ t : List (Fin 7), t.length < u.length → f t = 0) : rhoFree x f u = epsFree x * f u := by
  rw [rhoFree_deriv x f u (fun t ht => hf t (by omega))]
  have h0 : ∀ g, act g f u = 0 := fun g => act_eq_zero g fun s hs => hf s (by omega)
  simp [h0]

theorem rhoFree_aug_vanish {x : R_114Free} (hx : epsFree x = 0) {n : ℕ} {f : DartLean.R_114.W.V}
    (hf : ∀ t : List (Fin 7), t.length < n → f t = 0) :
    ∀ t : List (Fin 7), t.length < n + 1 → rhoFree x f t = 0 := by
  intro t ht
  by_cases h : t.length < n
  · exact rhoFree_vanish x hf t h
  · rw [rhoFree_local x f t (fun s hs => hf s (by omega)), hx, zero_mul]

theorem rhoFree_quartic {r₁ r₂ r₃ r₄ : R_114Free} (h₁ : epsFree r₁ = 0) (h₂ : epsFree r₂ = 0)
    (h₃ : epsFree r₃ = 0) (h₄ : epsFree r₄ = 0) : rhoFree (r₁ * r₂ * r₃ * r₄) = 0 := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [map_mul, mul_apply_eq_comp, LinearMap.zero_apply, Pi.zero_apply]
  have v0 : ∀ t : List (Fin 7), t.length < 0 → f t = 0 := fun t ht => absurd ht (by omega)
  have v4 := rhoFree_aug_vanish h₁ (rhoFree_aug_vanish h₂ (rhoFree_aug_vanish h₃
    (rhoFree_aug_vanish h₄ v0)))
  by_cases hu : u.length < 4
  · exact v4 u hu
  · cases hn : isNormalC (enc u) with
    | false => rw [rhoFree_of_not_normal _ _ hn, h₁, zero_mul]
    | true => exact absurd (normal_word hn).2.1 (by omega)

theorem A0 : R_114.A 0 = FreeAlgebra.ι (ZMod 2) 0 := rfl
theorem A1 : R_114.A 1 = FreeAlgebra.ι (ZMod 2) 1 := rfl
theorem A2 : R_114.A 2 = FreeAlgebra.ι (ZMod 2) 2 := rfl
theorem B0 : R_114.B 0 = FreeAlgebra.ι (ZMod 2) 3 := rfl
theorem B1 : R_114.B 1 = FreeAlgebra.ι (ZMod 2) 4 := rfl
theorem B2 : R_114.B 2 = FreeAlgebra.ι (ZMod 2) 5 := rfl

theorem rhoFree_rel {x y : R_114Free} (h : R_114.Rel x y) : rhoFree x = rhoFree y := by
  have hr2 : ∀ k : Fin 5, rhoFree ((rel2P k).map fw).sum = 0 := fun k => rhoFree_sum_eq_zero (rel2_ok k)
  cases h with
  | a0b0 => rw [map_zero, ← hr2 0]; simp [rel2P, fw, A0, B0]
  | a1b2_a2b1 => rw [map_zero, ← hr2 1]; simp [rel2P, fw, A1, A2, B1, B2]
  | a0b1_a1b0 => rw [map_zero, ← hr2 2]; simp [rel2P, fw, A0, A1, B0, B1]
  | a0b2_a1b1_a2b0 => rw [map_zero, ← hr2 3]; simp [rel2P, fw, add_assoc, A0, A1, A2, B0, B1, B2]
  | a2b2 => rw [map_zero, ← hr2 4]; simp [rel2P, fw, A2, B2]
  | a0rb0 r hr =>
      rw [map_zero]
      refine LinearMap.ext fun f => funext fun u => ?_
      rw [show R_114.A 0 = FreeAlgebra.ι (ZMod 2) 0 from rfl,
        show R_114.B 0 = FreeAlgebra.ι (ZMod 2) 3 from rfl, rhoFree_sandwich 0 3 hr]
      have := fun g => rhoFree_sum_eq_zero (s_ok g).1
      simp only [Inst.poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp [this]
  | a2rb2 r hr =>
      rw [map_zero]
      refine LinearMap.ext fun f => funext fun u => ?_
      rw [show R_114.A 2 = FreeAlgebra.ι (ZMod 2) 2 from rfl,
        show R_114.B 2 = FreeAlgebra.ι (ZMod 2) 5 from rfl, rhoFree_sandwich 2 5 hr]
      have := fun g => rhoFree_sum_eq_zero (s_ok g).2.1
      simp only [Inst.poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp [this]
  | asumrbsum r hr =>
      rw [map_zero]
      refine LinearMap.ext fun f => funext fun u => ?_
      rw [show R_114.A 0 = FreeAlgebra.ι (ZMod 2) 0 from rfl,
        show R_114.A 1 = FreeAlgebra.ι (ZMod 2) 1 from rfl,
        show R_114.A 2 = FreeAlgebra.ι (ZMod 2) 2 from rfl,
        show R_114.B 0 = FreeAlgebra.ι (ZMod 2) 3 from rfl,
        show R_114.B 1 = FreeAlgebra.ι (ZMod 2) 4 from rfl,
        show R_114.B 2 = FreeAlgebra.ι (ZMod 2) 5 from rfl]
      simp only [add_mul, mul_add, map_add, LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply,
        Pi.zero_apply, rhoFree_sandwich _ _ hr]
      simp only [← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_eq_zero fun g _ => ?_
      have := congrArg (fun φ : Module.End (ZMod 2) DartLean.R_114.W.V => φ f u) (rhoFree_sum_eq_zero (s_ok g).2.2)
      simp only [Inst.poly, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil, List.sum_cons, List.sum_nil, add_zero,
        map_add, LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply, Pi.zero_apply] at this
      rw [← mul_zero ((R_114T.thetaFree r).lin g), ← this]
      ring
  | quartic r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄ => rw [rhoFree_quartic h₁ h₂ h₃ h₄, map_zero]

/-- The representation of `R_114`. -/
noncomputable def rho : R_114 →ₐ[ZMod 2] Module.End (ZMod 2) DartLean.R_114.W.V :=
  RingQuot.liftAlgHom (ZMod 2) ⟨rhoFree, fun _ _ h => rhoFree_rel h⟩

@[simp] theorem rho_mk (x : R_114Free) : rho (R_114.mk x) = rhoFree x := by
  rw [rho, R_114.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The indicator of a word. -/
def δw (v : List (Fin 7)) : DartLean.R_114.W.V := fun t => if t = v then 1 else 0

theorem extra_spec : ∀ c ∈ normalList, ∀ i : Fin 7, ∀ t ∈ extraC i.val c,
    isNormalC (enc (i :: dec t)) = false := by
  intro c hc i
  rw [← extraCF_eq i.isLt]
  revert i
  revert c
  decide +kernel

theorem act_δw (i : Fin 7) (v : List (Fin 7)) (h : isNormalC (enc (i :: v)) = true) :
    act i (δw v) = δw (i :: v) := by
  funext u
  rw [act_apply]
  cases hu : isNormalC (enc u) with
  | false =>
      rw [preC_of_not_normal hu]
      have : u ≠ i :: v := by rintro rfl; rw [h] at hu; cases hu
      simp [δw, this]
  | true =>
      obtain ⟨hm, hlen, -⟩ := normal_word hu
      have hex : ((extraC i.val (enc u)).map fun t => δw v (dec t)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        have := extra_spec _ hm i t ht
        have hne : dec t ≠ v := by rintro rfl; rw [h] at this; cases this
        simp [δw, hne]
      simp only [preC, hu, ite_true, List.map_append, List.sum_append, hex, add_zero]
      cases u with
      | nil =>
          have : ¬ (enc [] % 8 = i.val + 1) := by simp [enc]
          simp [this, δw]
      | cons x u' =>
          have hx := x.isLt
          have hmod : enc (x :: u') % 8 = x.val + 1 := by simp only [enc]; omega
          have hdiv : enc (x :: u') / 8 = enc u' := by simp only [enc]; omega
          have hdec : dec (enc u') = u' := dec_enc u' (by simp at hlen; omega)
          by_cases hxi : x = i
          · subst hxi
            simp [hmod, hdiv, hdec, δw]
          · have : ¬ (x.val = i.val) := fun h' => hxi (Fin.ext h')
            simp [hmod, this, δw, hxi]

/-- A word of `R_114`. -/
noncomputable def mkR (w : List (Fin 7)) : R_114 := R_114.mk (fw w)

/-- `Φ x`: the coordinates of `x`. -/
noncomputable def Φ (x : R_114) : DartLean.R_114.W.V := rho x (δw [])

theorem Φ_mkR {w : List (Fin 7)} (h : isNormalC (enc w) = true) : Φ (mkR w) = δw w := by
  induction w with
  | nil => simp [Φ, mkR]
  | cons i v ih =>
      have hv : isNormalC (enc v) = true := by
        obtain ⟨-, -, -, h4, -⟩ := checkPre_spec _ (normal_word h).1
        rcases h4 with h4 | h4
        · simp [enc] at h4
        · have : enc (i :: v) / 8 = enc v := by have := i.isLt; simp only [enc]; omega
          rwa [this] at h4
      have := ih hv
      simp only [Φ, mkR, rho_mk] at this ⊢
      rw [fw_cons, map_mul, mul_apply_eq_comp, this, rhoFree_ι, act_δw i v h]

/-! ### Upper bound: the normal words span -/

@[simp] theorem mkR_nil : mkR [] = 1 := by simp [mkR]

theorem mkR_cons (i : Fin 7) (w : List (Fin 7)) : mkR (i :: w) = DartLean.R_114.W.gen i * mkR w := by
  simp [mkR, fw_cons, DartLean.R_114.W.gen]

theorem mkR_append (v w : List (Fin 7)) : mkR (v ++ w) = mkR v * mkR w := by
  simp [mkR, fw, map_list_prod]

theorem rel2_zero (k : Fin 5) : ((rel2P k).map mkR).sum = 0 := by
  fin_cases k
  · simpa [rel2P, mkR_cons, DartLean.R_114T.gen_zero, DartLean.R_114T.gen_three] using R_114.a_mul_b_zero
  · simpa [rel2P, mkR_cons, DartLean.R_114T.gen_one, DartLean.R_114T.gen_two, DartLean.R_114T.gen_four, DartLean.R_114T.gen_five] using R_114.rel_a1b2_a2b1
  · simpa [rel2P, mkR_cons, DartLean.R_114T.gen_zero, DartLean.R_114T.gen_one, DartLean.R_114T.gen_three, DartLean.R_114T.gen_four] using R_114.rel_a0b1_a1b0
  · simpa [rel2P, mkR_cons, DartLean.R_114T.gen_zero, DartLean.R_114T.gen_one, DartLean.R_114T.gen_two, DartLean.R_114T.gen_three, DartLean.R_114T.gen_four, DartLean.R_114T.gen_five, add_assoc] using
      R_114.rel_a0b2_a1b1_a2b0
  · simpa [rel2P, mkR_cons, DartLean.R_114T.gen_two, DartLean.R_114T.gen_five] using R_114.rel_a2b2

/-- **Every relator instance vanishes in `R_114`.** -/
theorem inst_zero (ι : Inst) : (ι.poly.map mkR).sum = 0 := by
  cases ι with
  | r k => exact rel2_zero k
  | l g k =>
      simp only [Inst.poly, List.map_map]
      rw [show (mkR ∘ fun w => g :: w) = fun w => DartLean.R_114.W.gen g * mkR w from funext fun w => mkR_cons g w,
        List.sum_map_mul_left, rel2_zero, mul_zero]
  | rt k g =>
      simp only [Inst.poly, List.map_map]
      rw [show (mkR ∘ fun w => w ++ [g]) = fun w => mkR w * DartLean.R_114.W.gen g from
          funext fun w => by simp [mkR_append, mkR_cons],
        List.sum_map_mul_right, rel2_zero, zero_mul]
  | s0 g =>
      simpa [Inst.poly, mkR_cons, DartLean.R_114T.gen_zero, DartLean.R_114T.gen_three, mul_assoc] using
        R_114.rel_a0rb0 (DartLean.R_114.W.gen g) (DartLean.R_114.W.eps_gen g)
  | s2 g =>
      simpa [Inst.poly, mkR_cons, DartLean.R_114T.gen_two, DartLean.R_114T.gen_five, mul_assoc] using
        R_114.rel_a2rb2 (DartLean.R_114.W.gen g) (DartLean.R_114.W.eps_gen g)
  | s1 g =>
      have := R_114.rel_asumrbsum (DartLean.R_114.W.gen g) (DartLean.R_114.W.eps_gen g)
      simp only [Inst.poly, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil, List.sum_cons, List.sum_nil, add_zero,
        mkR_cons, mkR_nil, mul_one, DartLean.R_114T.gen_zero, DartLean.R_114T.gen_one, DartLean.R_114T.gen_two, DartLean.R_114T.gen_three, DartLean.R_114T.gen_four, DartLean.R_114T.gen_five]
      rw [← this]
      noncomm_ring

theorem cert_spec : ∀ c ∈ normalList, ∀ i : Fin 7, isNormalC (enc (i :: dec c)) = true ∨
    3 ≤ (dec c).length ∨ certOk (enc (i :: dec c)) = true := by decide +kernel

/-- The normal codes. -/
def NWs : Finset ℕ := normalList.toFinset

/-- The index type of the normal basis. -/
abbrev NW : Type := ↥NWs

theorem card_NWs : NWs.card = 310 := by
  have h : normalList.IsChain (· < ·) := by decide +kernel
  rw [NWs, List.toFinset_card_of_nodup h.pairwise.nodup]
  decide +kernel

theorem mem_NWs {c : ℕ} : c ∈ NWs ↔ c ∈ normalList := List.mem_toFinset

theorem natCard_coord : Nat.card (NW → ZMod 2) = 2 ^ 310 := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_finsetCard, card_NWs]

/-- The span of the normal words. -/
noncomputable def S : Submodule (ZMod 2) R_114 :=
  Submodule.span (ZMod 2) (Set.range fun c : NW => mkR (dec c))

theorem mkR_mem_S {c : ℕ} (hc : c ∈ normalList) : mkR (dec c) ∈ S :=
  Submodule.subset_span ⟨⟨c, mem_NWs.mpr hc⟩, rfl⟩

theorem mkR_mem_S_of_normal {w : List (Fin 7)} (h : isNormalC (enc w) = true) : mkR w ∈ S := by
  obtain ⟨hm, -, hd⟩ := normal_word h
  have := mkR_mem_S hm
  rwa [hd] at this

theorem mem_S_of_certOk {w : List (Fin 7)} (hw : w.length ≤ 8) (h : certOk (enc w) = true) :
    mkR w ∈ S := by
  unfold certOk at h
  cases hl : certLookup (enc w) with
  | none => rw [hl] at h; cases h
  | some p =>
      obtain ⟨nf, insts⟩ := p
      rw [hl] at h
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hnf, ⟨hmask, hlt⟩, hlen⟩ := h
      have hsum := sum_eq_zero_of_maskC DartLean.R_114.add_self (fun t => mkR (dec t)) _ hlt hmask
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hsum
      have hinst : ((insts.flatMap fun ι => ι.poly.map enc).map fun t => mkR (dec t)).sum = 0 := by
        rw [sum_flatMap_map]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨ι, hι, rfl⟩ := List.mem_map.mp hx
        rw [List.map_map, ← inst_zero ι]
        congr 1
        refine List.map_congr_left fun v hv => ?_
        simp only [Function.comp_apply, dec_enc v (hlen ι hι v hv)]
      rw [hinst, add_zero, dec_enc w hw] at hsum
      have : mkR w = (nf.map fun t => mkR (dec t)).sum := by
        rw [← sub_eq_zero, sub_eq_add_neg, R_114.neg_eq, hsum]
      rw [this]
      refine list_sum_mem (S := S) fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact mkR_mem_S (mem_normalList (hnf t ht))

theorem gen_mul_mem_S (i : Fin 7) {c : ℕ} (hc : c ∈ normalList) : DartLean.R_114.W.gen i * mkR (dec c) ∈ S := by
  rw [← mkR_cons]
  have hlen := (checkPre_spec _ hc).2.2.1
  rcases cert_spec c hc i with h | h | h
  · exact mkR_mem_S_of_normal h
  · obtain ⟨x, y, z, rest, hd⟩ : ∃ x y z rest, dec c = x :: y :: z :: rest := by
      match dec c, h with
      | x :: y :: z :: rest, _ => exact ⟨x, y, z, rest, rfl⟩
    rw [hd, mkR_cons, mkR_cons, mkR_cons, ← mul_assoc, ← mul_assoc,
      R_114.quartic _ _ _ _ (DartLean.R_114.W.eps_gen i) (DartLean.R_114.W.eps_gen x) (DartLean.R_114.W.eps_gen y) (by
        rw [mkR_cons, map_mul, DartLean.R_114.W.eps_gen, zero_mul])]
    exact S.zero_mem
  · exact mem_S_of_certOk (by simp; omega) h

theorem mk_mul_mem_S (x : R_114Free) : ∀ s ∈ S, R_114.mk x * s ∈ S := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      intro s hs
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem r hs
  | grade1 i =>
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
          obtain ⟨⟨c, hc⟩, rfl⟩ := hs
          exact gen_mul_mem_S i (mem_NWs.mp hc)
      | zero => rw [mul_zero]; exact S.zero_mem
      | add s t _ _ hs ht => rw [mul_add]; exact S.add_mem hs ht
      | smul r s _ hs => rw [mul_smul_comm]; exact S.smul_mem r hs
  | add x y hx hy => intro s hs; rw [map_add, add_mul]; exact S.add_mem (hx s hs) (hy s hs)
  | mul x y hx hy => intro s hs; rw [map_mul, mul_assoc]; exact hx _ (hy s hs)

/-- **The normal words span `R_114`.** -/
theorem S_eq_top : S = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨x, rfl⟩ := R_114.mk_surjective z
  have h1 : (1 : R_114) ∈ S := by
    have := mkR_mem_S (c := 0) (by decide +kernel)
    simpa [show dec 0 = [] from rfl] using this
  simpa using mk_mul_mem_S x 1 h1

theorem card_le : Nat.card R_114 ≤ 2 ^ 310 := by
  have : Finite R_114 := P_43_R_114
  have hsurj : Function.Surjective (Fintype.linearCombination (ZMod 2) fun c : NW => mkR (dec c)) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact S_eq_top
  calc Nat.card R_114 ≤ Nat.card (NW → ZMod 2) := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 ^ 310 := natCard_coord

/-! ### Lower bound: the coordinate map -/

/-- The coordinate map. -/
noncomputable def Ψ : R_114 →ₗ[ZMod 2] (NW → ZMod 2) where
  toFun x c := Φ x (dec c)
  map_add' x y := by funext c; simp [Φ]
  map_smul' r x := by funext c; simp [Φ]

theorem dec_injective_normal {c c' : ℕ} (hc : c ∈ normalList) (hc' : c' ∈ normalList)
    (h : dec c = dec c') : c = c' := by
  rw [← (checkPre_spec _ hc).2.1, ← (checkPre_spec _ hc').2.1, h]

theorem Ψ_mkR (c : NW) : Ψ (mkR (dec c)) = Pi.single c 1 := by
  have hc := mem_NWs.mp c.property
  funext c'
  have hn : isNormalC (enc (dec c)) = true := by rw [(checkPre_spec _ hc).2.1]; exact (checkPre_spec _ hc).1
  change Φ (mkR (dec c)) (dec c') = _
  rw [Φ_mkR hn, δw, Pi.single_apply]
  by_cases h : c' = c
  · simp [h]
  · have : dec c' ≠ dec c := fun h' =>
      h (Subtype.ext (dec_injective_normal (mem_NWs.mp c'.property) hc h'))
    simp [h, this]

theorem Ψ_surjective : Function.Surjective Ψ := by
  intro φ
  refine ⟨∑ c : NW, φ c • mkR (dec c), ?_⟩
  simp only [map_sum, map_smul, Ψ_mkR]
  funext c'
  simp [Finset.sum_apply, Pi.single_apply]

/-- **`|R_114| = 2 ^ 310`.** -/
theorem card_eq : Nat.card R_114 = 2 ^ 310 := by
  have : Finite R_114 := P_43_R_114
  refine le_antisymm card_le ?_
  calc 2 ^ 310 = Nat.card (NW → ZMod 2) := natCard_coord.symm
    _ ≤ Nat.card R_114 := Nat.card_le_card_of_surjective _ Ψ_surjective

theorem Ψ_injective : Function.Injective Ψ := by
  have : Finite R_114 := P_43_R_114
  have : Fintype R_114 := Fintype.ofFinite _
  have hc : Fintype.card R_114 = Fintype.card (NW → ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, card_eq, ← natCard_coord, Nat.card_eq_fintype_card]
  exact ((Fintype.bijective_iff_surjective_and_card Ψ).mpr ⟨Ψ_surjective, hc⟩).1

end R_114.N

end DartLean
