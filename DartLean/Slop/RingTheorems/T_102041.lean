module

public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.ChainConditions.SingularAnnihilatorDescent
public import DartLean.Slop.RingTheorems.T_101310

@[expose] public section

/-! # Annihilator ACC in one-sided Goldie rings of finite opposite uniform dimension

A strictly ascending chain of left annihilators gives a strictly ascending chain of
common kernels of right multiplications. Choose a two-sided target ideal of least
right uniform dimension supporting such a chain. A relative form of the
maximal-annihilator argument of Goodearl, *Ring Theory: Nonsingular Rings and Modules*
(1976), Proposition 3.31, gives a nilpotent action on this ideal. Restricting the
chain first to the first layer of this action and then to a singular submodule
produces a target whose left annihilator is simultaneously larger and smaller.
No exact published statement of the implication was identified.
-/

namespace DartLean

open MulOpposite AnnihilatorTransfer SingularAnnihilatorDescent

namespace GoldieOppositeACC

variable {R : Type*} [Ring R]

/-- The left multipliers whose kernels are essential in the right module of a two-sided ideal. -/
private def essentialMultipliers (M : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk'
    {a | ∀ u ∈ M, u ≠ 0 → ∃ t, u * t ≠ 0 ∧ a * (u * t) = 0}
    (fun u _ hu => ⟨1, by simpa using hu, zero_mul _⟩)
    (by
      intro a b ha hb u hu hu0
      obtain ⟨s, hs, hsa⟩ := ha u hu hu0
      obtain ⟨t, ht, htb⟩ := hb (u * s) (M.mul_mem_right _ _ hu) hs
      exact ⟨s * t, by simpa only [mul_assoc] using ht, by
        rw [← mul_assoc u s t, add_mul, ← mul_assoc, hsa, zero_mul, htb, add_zero]⟩)
    (fun {a} ha u hu hu0 => by
      obtain ⟨s, hs, hsa⟩ := ha u hu hu0
      exact ⟨s, hs, by rw [neg_mul, hsa, neg_zero]⟩)
    (fun {a b} hb u hu hu0 => by
      obtain ⟨s, hs, hsb⟩ := hb u hu hu0
      exact ⟨s, hs, by rw [mul_assoc, hsb, mul_zero]⟩)
    (fun {a b} ha u hu hu0 => by
      by_cases h : b * u = 0
      · exact ⟨1, by simpa using hu0, by rw [mul_one, mul_assoc, h, mul_zero]⟩
      · obtain ⟨s, hs, hsa⟩ := ha (b * u) (M.mul_mem_left _ _ hu) h
        refine ⟨s, fun hz => hs (by rw [mul_assoc, hz, mul_zero]), ?_⟩
        simpa only [mul_assoc] using hsa)

private theorem mem_essentialMultipliers {M : TwoSidedIdeal R} {a : R} :
    a ∈ essentialMultipliers M ↔
      ∀ u ∈ M, u ≠ 0 → ∃ t, u * t ≠ 0 ∧ a * (u * t) = 0 := by
  simp [essentialMultipliers]

/-- Relative maximal-annihilator argument for the right module of a two-sided ideal. -/
private theorem exists_pow_kills (M : TwoSidedIdeal R) (hacc : P_89.right R) :
    ∃ d : ℕ, ∀ u ∈ M, u ∈ killedBy ((essentialMultipliers M).asIdeal ^ d) := by
  classical
  let I := (essentialMultipliers M).asIdeal
  let ann (S : Set R) : LeftAnnihilatorPoset Rᵐᵒᵖ :=
    ⟨leftAnnihilator (op '' S), _, rfl⟩
  have ha (S : Set R) (c : R) : op c ∈ (ann S : Ideal Rᵐᵒᵖ) ↔
      ∀ x ∈ S, x * c = 0 := by
    change op c ∈ leftAnnihilator (op '' S) ↔ _
    simp [← op_mul]
  let A : ℕ →o LeftAnnihilatorPoset Rᵐᵒᵖ :=
    ⟨fun n => ann (I ^ n : Ideal R), fun i j hij c hc => by
      have hh := (ha (I ^ i : Ideal R) c.unop).mp hc
      exact (ha (I ^ j : Ideal R) c.unop).mpr fun x hx => hh x (Ideal.pow_le_pow_right hij hx)⟩
  have hwf := wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) hacc
  obtain ⟨d, hd⟩ := WellFoundedGT.monotone_chain_condition A
  refine ⟨d, ?_⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨u, hu, hkill⟩ := hbad
  let bad (u : R) : Prop := u ∈ M ∧ u ∉ killedBy (I ^ d)
  obtain ⟨L, ⟨v, hv, hL⟩, hmax⟩ := hwf.has_min
    {L | ∃ v, bad v ∧ L = ann {v}} ⟨ann {u}, u, ⟨hu, hkill⟩, rfl⟩
  have hv0 : v ≠ 0 := fun h => hv.2 (h ▸ (killedBy (I ^ d)).zero_mem)
  have hk (a : R) (haI : a ∈ I) : a * v ∈ killedBy (I ^ d) := by
    by_contra hz
    obtain ⟨t, ht, hat⟩ := mem_essentialMultipliers.mp haI v hv.1 hv0
    have hlt : ann {v} < ann {a * v} := by
      apply lt_of_le_of_ne
      · intro c hc
        have hvc := (ha {v} c.unop).mp hc v (by simp)
        exact (ha {a * v} c.unop).mpr (by simp [mul_assoc, hvc])
      · intro he
        have hmem : op t ∈ (ann {a * v} : Ideal Rᵐᵒᵖ) :=
          (ha _ _).mpr (by simpa [mul_assoc] using hat)
        have hmem' : op t ∈ (ann {v} : Ideal Rᵐᵒᵖ) := he ▸ hmem
        exact ht ((ha _ _).mp hmem' v (by simp))
    exact hmax (ann {a * v}) ⟨a * v, ⟨M.mul_mem_left _ _ hv.1, hz⟩, rfl⟩ (hL ▸ hlt)
  have hsuccessor : op v ∈ (A (d + 1) : Ideal Rᵐᵒᵖ) := by
    apply (ha _ _).mpr
    intro x hx
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hx
    refine Submodule.mul_induction_on hx (fun b hb a haI => ?_) (fun x y hx hy => ?_)
    · rw [mul_assoc]
      exact hk a haI b hb
    · rw [add_mul, hx, hy, add_zero]
  have hstable : A d = A (d + 1) := hd _ (Nat.le_succ d)
  have hground : op v ∈ (A d : Ideal Rᵐᵒᵖ) := by rwa [hstable]
  exact hv.2 ((ha _ _).mp hground)

/-- Restrict the source to the elements whose evaluations lie in a chosen target. -/
private def landing (P : Submodule R R) (V : Set R) (M : Submodule R R) : Submodule R R :=
  P ⊓ ⨅ y : V, M.comap (LinearMap.mulRight R y)

private theorem mem_landing (P : Submodule R R) (V : Set R) (M : Submodule R R) (x : R) :
    x ∈ landing P V M ↔ x ∈ P ∧ ∀ y ∈ V, x * y ∈ M := by
  simp [landing, Subtype.forall]

private theorem kerSub_mono (P : Submodule R R) {V : ℕ → Set R} (hV : Antitone V) :
    Monotone (fun k => kerSub P (V k)) :=
  fun _ _ h _ hx => ⟨hx.1, fun y hy => hx.2 y (hV h hy)⟩

private theorem good_of_tail {P M : Submodule R R} {V : ℕ → Set R}
    (hV : Antitone V) (hA : StrictMono (fun k => kerSub P (V k))) (N : ℕ)
    (hland : ∀ n ≥ N, ∀ x ∈ kerSub P (V n), ∀ y ∈ V N, x * y ∈ M) : Good M := by
  let P' := landing P (V N) M
  have hker (k : ℕ) : kerSub P' (V (N + k)) = kerSub P (V (N + k)) := by
    ext x
    change (x ∈ P' ∧ _) ↔ x ∈ P ∧ _
    refine ⟨fun hx => ⟨((mem_landing ..).mp hx.1).1, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
    exact (mem_landing ..).mpr ⟨hx.1, hland _ (Nat.le_add_right N k) _ hx⟩
  refine ⟨P', fun k => V (N + k), fun _ _ h => hV (Nat.add_le_add_left h N),
    fun x hx y hy => ((mem_landing ..).mp hx).2 y (by simpa using hy),
    fun j hj x hx y hy => ?_, fun k l hkl => ?_⟩
  · rw [mul_assoc]
    exact hj _ (((mem_landing ..).mp hx).2 y (by simpa using hy))
  · change kerSub P' (V (N + k)) < kerSub P' (V (N + l))
    rw [hker, hker]
    exact hA (Nat.add_lt_add_left hkl N)

private theorem good_restrict_nilpotent_layer (I : Ideal R) [I.IsTwoSided]
    (M : Submodule R R) (d : ℕ) (P : Submodule R R) (V : ℕ → Set R)
    (hV : Antitone V) (hA : StrictMono (fun k => kerSub P (V k)))
    (hprod : ∀ x ∈ P, ∀ y ∈ V 0, x * y ∈ M ⊓ killedBy (I ^ d)) :
    Good (M ⊓ killedBy I) := by
  classical
  induction d generalizing P V with
  | zero =>
    exfalso
    refine (hA (Nat.zero_lt_one)).not_ge fun x hx => ⟨hx.1, fun y hy => ?_⟩
    have h := (hprod x hx.1 y hy).2 (1 : R) (by
      rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    simpa using h
  | succ d ih =>
    let L := landing P (V 0) (killedBy (I ^ d))
    let B (n : ℕ) := kerSub L (V n)
    have hB : Monotone B := kerSub_mono L hV
    by_cases hstab : ∃ N, ∀ n ≥ N, B n ≤ B N
    · obtain ⟨N, hN⟩ := hstab
      refine good_of_tail hV hA N fun n hn x hx y hy => ⟨(hprod x hx.1 y (hV (Nat.zero_le N) hy)).1, ?_⟩
      intro a ha
      change a * (x * y) = 0
      have hax : a * x ∈ B n := by
        refine ⟨(mem_landing ..).mpr ⟨P.smul_mem a hx.1, fun z hz => ?_⟩,
          ((kerSub P (V n)).smul_mem a hx).2⟩
        intro b hb
        change b * (a * x * z) = 0
        rw [mul_assoc a x z, ← mul_assoc b a (x * z)]
        apply (hprod x hx.1 z hz).2
        rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
        exact Ideal.mul_mem_mul hb ha
      simpa only [mul_assoc] using (hN n hn hax).2 y hy
    · push Not at hstab
      have hex (n : ℕ) : ∃ m, n < m ∧ B n < B m := by
        obtain ⟨m, hnm, hm⟩ := hstab n
        exact ⟨m, lt_of_le_of_ne hnm (fun he => hm (he ▸ le_rfl)), lt_of_le_not_ge (hB hnm) hm⟩
      choose next hn hstep using hex
      let g : ℕ → ℕ := fun n => next^[n] 0
      have hg_step (n : ℕ) : g (n + 1) = next (g n) := Function.iterate_succ_apply' ..
      have hg : StrictMono g := strictMono_nat_of_lt_succ fun n => by
        rw [hg_step]
        exact hn _
      refine ih L (V ∘ g) (hV.comp_monotone hg.monotone)
        (strictMono_nat_of_lt_succ fun n => ?_) ?_
      · change B (g n) < B (g (n + 1))
        rw [hg_step]
        exact hstep _
      · intro x hx y hy
        have hx' := (mem_landing ..).mp hx
        have hy' : y ∈ V 0 := hV (Nat.zero_le (g 0)) hy
        exact ⟨(hprod x hx'.1 y hy').1, hx'.2 y hy'⟩

/-- The submodule of elements singular over the quotient by the annihilator of the target
is a two-sided ideal. -/
private def singularTarget (M : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (singSub M.asIdeal : Set R) (singSub M.asIdeal).zero_mem
    (singSub M.asIdeal).add_mem (singSub M.asIdeal).neg_mem
    (fun {_ _} hb => (singSub M.asIdeal).smul_mem _ hb)
    (fun {a b} ha => ⟨M.mul_mem_right a b ha.1, fun c hc => by
      obtain ⟨r, hr, hkill⟩ := ha.2 c hc
      exact ⟨r, hr, by rw [← mul_assoc, hkill, zero_mul]⟩⟩)

private theorem mem_singularTarget {M : TwoSidedIdeal R} {a : R} :
    a ∈ singularTarget M ↔ a ∈ singSub M.asIdeal := by
  unfold singularTarget
  exact TwoSidedIdeal.mem_mk' (R := R) _ _ _ _ _ _ _

private theorem good_singularTarget (hacc : P_89.right R) (hdim : HasFiniteUniformDimension R R)
    {M : TwoSidedIdeal R} (h : Good M.asIdeal) : Good (singularTarget M).asIdeal := by
  classical
  obtain ⟨P, V, hV, hPM, hJ, hA⟩ := h
  obtain ⟨F, hF, hFV⟩ := exists_finset_leftAnnihilator_eq hacc (V 0)
  let f : R →ₗ[R] (Fin F.card → R) :=
    LinearMap.pi fun i => LinearMap.mulRight R (F.equivFin.symm i : R)
  have heval (a : R) (i : Fin F.card) : f a i = a * (F.equivFin.symm i : R) := rfl
  have hf (a : R) (ha : f a = 0) : a ∈ leftAnnihilator (V 0) := by
    rw [← hFV]
    intro y hy
    simpa [heval] using congrFun ha (F.equivFin ⟨y, hy⟩)
  obtain ⟨N, hN⟩ := exists_isEssentialIn_of_monotone
    (hasFiniteUniformDimension_pi_fin hdim F.card) (fun n => (kerSub P (V n)).map f)
    (fun _ _ hnm => Submodule.map_mono (hA.monotone hnm))
  refine good_of_tail hV hA N fun n hn x hx y hy => ?_
  apply mem_singularTarget.mpr
  have hy0 := hV (Nat.zero_le N) hy
  refine ⟨hPM x hx.1 y hy0, fun a ha => ?_⟩
  have hax : a * x ∈ kerSub P (V n) := (kerSub P (V n)).smul_mem a hx
  by_cases hazero : f (a * x) = 0
  · exact ⟨1, by simpa using ha, by rw [one_mul, ← mul_assoc]; exact hf _ hazero y hy0⟩
  obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn (hN n hn)
    (Submodule.mem_map_of_mem hax) hazero
  rw [← map_smul, smul_eq_mul] at hr0 hrN
  obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hrN
  refine ⟨r, fun hra => hr0 (funext fun i => ?_), ?_⟩
  · rw [heval, ← mul_assoc]
    exact hJ _ hra x hx.1 _ (hF (F.equivFin.symm i).property)
  · have hdiff : f (r * (a * x) - w) = 0 := by rw [map_sub, hwe, sub_self]
    have hkill := hf _ hdiff y hy0
    rw [sub_mul, hw.2 y hy, sub_zero] at hkill
    simpa only [mul_assoc] using hkill

/-- The left annihilator grows strictly on passage to the singular target. -/
private theorem not_leftAnnihilator_singularTarget_le (hacc : P_89.right R)
    {M : TwoSidedIdeal R} (h : Good M.asIdeal) :
    ¬ leftAnnihilator (singularTarget M : Set R) ≤ leftAnnihilator (M : Set R) := by
  intro hle
  obtain ⟨P, V, _, hPM, _, hA⟩ := h
  have hone : (1 : R) ∉ lann (M : Set R) := by
    intro ht
    obtain ⟨x, hx1, hx0⟩ := exists_mem_notMem_of_lt (hA (Nat.zero_lt_one))
    exact hx0 ⟨hx1.1, fun y hy => by simpa using ht _ (hPM x hx1.1 y hy)⟩
  obtain ⟨F, hF, he⟩ := exists_finset_leftAnnihilator_eq hacc (singularTarget M : Set R)
  obtain ⟨r, hr, hrF⟩ := exists_kill_finset F (fun a ha =>
    (mem_singularTarget.mp (hF ha)).2) hone
  rw [mul_one] at hr hrF
  exact hr (hle (he ▸ hrF))

private theorem isEssentialIn_of_udimIn_le (hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ)
    {U M : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} (hUM : U ≤ M) (h : udimIn M ≤ udimIn U) :
    IsEssentialIn U M := by
  refine ⟨hUM, fun C hC hC0 hdisj => ?_⟩
  obtain ⟨n, E, hE, hUE⟩ := exists_isUniformSum_isEssentialIn hdim U
  have hd : Disjoint E C := disjoint_iff.mpr (le_antisymm (hdisj ▸ inf_le_inf_right _ hUE.le) bot_le)
  have hdimle : ((n + 1 : ℕ) : ℕ∞) ≤ udimIn U :=
    ((hasIndepChain_le_udimIn
      (HasIndepChain.add hd hE.hasIndepChain (hasIndepChain_one_iff.mpr hC0))).trans
      (udimIn_mono (sup_le (hUE.le.trans hUM) hC))).trans h
  rw [udimIn_eq_of_isUniformSum hE hUE] at hdimle
  exact absurd (ENat.natCast_le_natCast.mp hdimle) (by omega)

private def killedTarget (M : TwoSidedIdeal R) (I : Ideal R) [I.IsTwoSided] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (M.asIdeal ⊓ killedBy I : Submodule R R)
    (Submodule.zero_mem _) (Submodule.add_mem _) (Submodule.neg_mem _)
    (fun {_ _} hb => (M.asIdeal ⊓ killedBy I : Submodule R R).smul_mem _ hb)
    (fun {a b} ha => ⟨M.mul_mem_right a b ha.1, fun c hc => by
      change c * (a * b) = 0
      rw [← mul_assoc, show c * a = 0 from ha.2 c hc, zero_mul]⟩)

private theorem mem_killedTarget {M : TwoSidedIdeal R} {I : Ideal R} [I.IsTwoSided] {a : R} :
    a ∈ killedTarget M I ↔ a ∈ M.asIdeal ⊓ killedBy I := by
  unfold killedTarget
  exact TwoSidedIdeal.mem_mk' (R := R) _ _ _ _ _ _ _

private theorem good_top_of_not_acc (h : ¬ P_89.left R) :
    Good (⊤ : TwoSidedIdeal R).asIdeal := by
  classical
  by_contra ht
  apply h
  intro A hA hmono
  by_contra hstop
  push Not at hstop
  have hstrict : StrictMono A := strictMono_nat_of_lt_succ fun n =>
    (hmono n).ssubset_of_not_superset (hstop n)
  let V (n : ℕ) := (rightAnnihilator (A n) : Set R)
  have hV : Antitone V := fun _ _ hnm => rightAnnihilator_antitone (hstrict.monotone hnm)
  have hker (n : ℕ) : (kerSub ⊤ (V n) : Set R) = A n := by
    obtain ⟨S, hS⟩ := hA n
    change A n = (leftAnnihilator S : Set R) at hS
    calc
      (kerSub ⊤ (V n) : Set R) = (leftAnnihilator (V n) : Set R) := by
        ext x
        change (x ∈ (⊤ : Submodule R R) ∧ _) ↔ _
        simp [mem_leftAnnihilator]
      _ = A n := by
        change (leftAnnihilator (rightAnnihilator (A n) : Set R) : Set R) = A n
        rw [hS, leftAnnihilator_rightAnnihilator_leftAnnihilator]
  apply ht
  refine ⟨⊤, V, hV, by simp, fun j hj x _ y _ => ?_, fun k l hkl => ?_⟩
  · have hj0 : j = 0 := by simpa using hj 1 (by simp)
    simp [hj0]
  · change kerSub ⊤ (V k) < kerSub ⊤ (V l)
    rw [← SetLike.coe_ssubset_coe, hker, hker]
    exact hstrict hkl

private theorem acc_left (hdL : P_85.left R) (hdR : P_85.right R) (hacc : P_89.right R) :
    P_89.left R := by
  classical
  by_contra hfail
  let rank (M : TwoSidedIdeal R) := (udimIn M.asIdealOpposite).toNat
  have hex : ∃ n, ∃ M : TwoSidedIdeal R, Good M.asIdeal ∧ rank M = n :=
    ⟨_, ⊤, good_top_of_not_acc hfail, rfl⟩
  obtain ⟨M, hM, hrank⟩ := Nat.find_spec hex
  obtain ⟨d, hd⟩ := exists_pow_kills M hacc
  let I := (essentialMultipliers M).asIdeal
  let U := killedTarget M I
  have hUle : U ≤ M := fun _ hx => (mem_killedTarget.mp hx).1
  have hU : Good U.asIdeal := by
    have hu : U.asIdeal = M.asIdeal ⊓ killedBy I := by
      ext x
      exact mem_killedTarget
    rw [hu]
    obtain ⟨P, V, hV, hPM, _, hA⟩ := hM
    exact good_restrict_nilpotent_layer I M.asIdeal d P V hV hA fun x hx y hy =>
      ⟨hPM x hx y hy, hd _ (hPM x hx y hy)⟩
  let Z := singularTarget U
  have hZ : Good Z.asIdeal := good_singularTarget hacc hdL hU
  have hZle : Z ≤ M := fun _ hx => hUle (mem_singularTarget.mp hx).1
  have hZrank : rank M ≤ rank Z :=
    hrank.symm ▸ Nat.find_min' hex ⟨Z, hZ, rfl⟩
  have hZdim : udimIn M.asIdealOpposite ≤ udimIn Z.asIdealOpposite := by
    have hfin (T : TwoSidedIdeal R) : udimIn T.asIdealOpposite ≠ ⊤ :=
      ne_top_of_le_ne_top (udim_ne_top hdR) (udimIn_le_udim _)
    rw [← ENat.natCast_toNat (hfin M), ← ENat.natCast_toNat (hfin Z)]
    exact ENat.natCast_le_natCast.mpr hZrank
  have hess : IsEssentialIn Z.asIdealOpposite M.asIdealOpposite :=
    isEssentialIn_of_udimIn_le hdR (TwoSidedIdeal.asIdealOpposite.monotone hZle) hZdim
  apply not_leftAnnihilator_singularTarget_le hacc hU
  intro a ha u hu
  have haI : a ∈ I := by
    apply mem_essentialMultipliers.mpr
    intro w hw hw0
    have hw' : op w ∈ M.asIdealOpposite := TwoSidedIdeal.mem_asIdealOpposite.mpr hw
    obtain ⟨r, hr0, hrZ⟩ := exists_smul_mem_of_isEssentialIn hess hw' (by simpa using hw0)
    rw [smul_eq_mul] at hr0 hrZ
    refine ⟨r.unop, fun h => hr0 (by simpa only [op_unop, op_mul, op_zero] using congrArg op h), ?_⟩
    exact ha _ (TwoSidedIdeal.mem_asIdealOpposite.mp hrZ)
  exact (mem_killedTarget.mp hu).2 a haI

end GoldieOppositeACC

/-- Left Goldie and finite right uniform dimension imply ACC on right annihilators. -/
@[dart_ring_theorem]
theorem T_102041 {R : Type*} [Ring R] : P_86.left R ∧ P_85.right R → P_89.right R := by
  rintro ⟨hGoldie, hdim⟩
  exact GoldieOppositeACC.acc_left hdim
    ((RingProperty.left_iff_right_op (P := P_85) R).mp hGoldie.1)
    ((RingProperty.left_iff_right_op (P := P_89) R).mp (P_89_left_of_wellFoundedGT hGoldie.2))

/-- Right Goldie and finite left uniform dimension imply ACC on left annihilators. -/
theorem T_102041_mirror {R : Type*} [Ring R] :
    P_86.right R ∧ P_85.left R → P_89.left R := by
  simpa only [← RingProperty.right_iff_left_op R, ← RingProperty.left_iff_right_op R]
    using (T_102041 (R := Rᵐᵒᵖ))

end DartLean
