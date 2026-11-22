module

public import DartLean.Slop.FreeAlgebra.CohnPathAlgebra
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

namespace DartLean
namespace CohnPath

/-! # Cohn path algebras of "locally finite acyclic" graphs are von Neumann regular

This file proves, on top of the normal form of `DartLean.Slop.FreeAlgebra.CohnPathAlgebra`, that a Cohn path
algebra `A` of a directed graph `E` is **von Neumann regular** as soon as every finite set of
vertices is contained in a set `H` of vertices which is

* closed under predecessors (if a path ends in `H` then it starts in `H`), and
* reached by only **finitely many** paths.

(The second condition forces `E` to be acyclic, and is the effective form of acyclicity used in
Abrams–Rangaswamy's theorem that `L_K(E)` is von Neumann regular exactly when `E` is acyclic.)

The proof is the elementwise one.  Given `a ∈ A`, expand `Φ a` in the monomial basis, let `H` be
a set as above containing the ranges of the monomials that occur, and let

`B_H := K·1 + span_K { p q* : r(p) = r(q) ∈ H } ⊆ End_K(PMod K V Edg)`.

Then `B_H` is a unital subalgebra containing `Φ a` (the multiplication table keeps the range
vertex inside `H`), and it is **semisimple**: it acts faithfully on the finite-dimensional module

`L := (⨁_{w ∈ H} M_w) ⊕ K·δ_{(u₀,[])}`,  `M_w := span_K {δ_x : x a path with range w}`

(`u₀` any vertex outside `H`), each summand of which is a *simple* `B_H`-module.  A module which
embeds in a finite direct sum of simple modules is semisimple, so `B_H` is a semisimple ring,
hence von Neumann regular, and the pseudo-inverse of `Φ a` produced inside `B_H` is again of the
form `Φ b` because `B_H ≤ Φ.range`.

The two ingredients special to Cohn path algebras are:

* `CKSys.basisFam_mul_basisFam`: the product of two monomials is `0` or a monomial whose range is
  the range of one of the two factors (a sharpening of `CKSys.basisFam_mul_mem_span`);
* `apply_eq_mapDomain_take`: the **truncation** lemma.  An element of `B_H` acts on the basis
  vector of a path `(u, m)` through the largest initial segment of `m` that stays inside `H`;
  this is what makes the action on `L` faithful.  It generalizes `apply_cons_ne_zero`.
-/

universe uV uE uK uA

variable {V : Type uV} {Edg : Type uE}

section Table

variable {sr rg : Edg → V}

/-- The range vertex of the monomial `p q*` indexed by `x`. -/
def PairIdx.rngv (x : PairIdx sr rg) : V := endp rg x.v x.l

theorem PairIdx.rngv_eq_of_u (x : PairIdx sr rg) : x.rngv = endp rg x.u x.k := x.endp_eq

/-! ### The refined multiplication table -/

namespace CKSys

variable {A : Type uA} [Ring A]

/-- **Sharpened multiplication table.**  The product of two monomials `p q*`, `p' q'*` is either
`0` or again a monomial, whose range vertex is the range vertex of one of the two factors.
(Compare `CKSys.basisFam_mul_mem_span`, which only records that the product lies in the span.) -/
theorem basisFam_mul_basisFam (S : CKSys A sr rg) (x y : PairIdx sr rg) :
    S.basisFam (some x) * S.basisFam (some y) = 0 ∨
      ∃ z : PairIdx sr rg, (z.rngv = x.rngv ∨ z.rngv = y.rngv) ∧
        S.basisFam (some x) * S.basisFam (some y) = S.basisFam (some z) := by
  obtain ⟨xv, xl, xu, xk, hxl, hxk, hxe⟩ := x
  obtain ⟨yv, yl, yu, yk, hyl, hyk, hye⟩ := y
  simp only [CKSys.basisFam_some, PairIdx.rngv]
  by_cases huv : xu = yv
  · subst huv
    by_cases hp : xk <+: yl
    · obtain ⟨t, rfl⟩ := hp
      have ht : IsPath sr rg (endp rg xu xk) t := hyl.of_append_right
      have hpath : IsPath sr rg xv (xl ++ t) := hxl.append (by rwa [hxe])
      have hend : endp rg xv (xl ++ t) = endp rg yu yk := by
        rw [endp_append, hxe, ← endp_append, hye]
      have hcalc : S.pth xv xl * S.pths xu xk * (S.pth xu (xk ++ t) * S.pths yu yk)
          = S.pth xv (xl ++ t) * S.pths yu yk := by
        rw [mul_assoc, ← mul_assoc (S.pths xu xk), S.pths_mul_pth_append hxk,
          ← mul_assoc, ← hxe, S.pth_mul_pth]
      exact Or.inr ⟨⟨xv, xl ++ t, yu, yk, hpath, hyk, hend⟩, Or.inr (hend.trans hye.symm), hcalc⟩
    · by_cases hq : yl <+: xk
      · obtain ⟨t, rfl⟩ := hq
        have ht : IsPath sr rg (endp rg yu yk) t := by
          have h2 := hxk.of_append_right (l := yl) (m := t)
          rwa [hye] at h2
        have hpath : IsPath sr rg yu (yk ++ t) := hyk.append ht
        have hend : endp rg xv xl = endp rg yu (yk ++ t) := by
          rw [hxe, endp_append, endp_append, hye]
        have hcalc : S.pth xv xl * S.pths xu (yl ++ t) * (S.pth xu yl * S.pths yu yk)
            = S.pth xv xl * S.pths yu (yk ++ t) := by
          rw [mul_assoc, ← mul_assoc (S.pths xu (yl ++ t)),
            S.pths_append_mul_pth hyl, hye, S.pths_mul_pths]
        exact Or.inr ⟨⟨xv, xl, yu, yk ++ t, hxl, hpath, hend⟩, Or.inl rfl, hcalc⟩
      · refine Or.inl ?_
        rw [mul_assoc, ← mul_assoc (S.pths xu xk), S.pths_mul_pth_eq_zero xu hp hq,
          zero_mul, mul_zero]
  · refine Or.inl ?_
    rw [mul_assoc, ← mul_assoc (S.pths xu xk), S.pths_mul_pth_of_ne xk yl huv, zero_mul, mul_zero]

end CKSys

end Table

/-! ### Truncation length -/

open scoped Classical in
/-- The length of the longest initial segment of `m` along which the path `(u, m)` stays inside
`H` (or `0` if there is none). -/
noncomputable def truncLen (rg : Edg → V) (H : Set V) (u : V) (m : List Edg) : ℕ :=
  Nat.findGreatest (fun k => endp rg u (List.take k m) ∈ H) m.length

open scoped Classical in
theorem truncLen_le (rg : Edg → V) (H : Set V) (u : V) (m : List Edg) :
    truncLen rg H u m ≤ m.length := Nat.findGreatest_le _

open scoped Classical in
theorem endp_take_truncLen_mem {rg : Edg → V} {H : Set V} {u : V} (m : List Edg) (hu : u ∈ H) :
    endp rg u (List.take (truncLen rg H u m) m) ∈ H :=
  Nat.findGreatest_spec (P := fun k => endp rg u (List.take k m) ∈ H) (Nat.zero_le _)
    (by simpa using hu)

open scoped Classical in
theorem le_truncLen {rg : Edg → V} {H : Set V} {u : V} {m : List Edg} {k : ℕ}
    (hk : k ≤ m.length) (h : endp rg u (List.take k m) ∈ H) : k ≤ truncLen rg H u m :=
  Nat.le_findGreatest hk h

/-- `(l.take n).drop j ++ l.drop n = l.drop j` when `j ≤ n`. -/
theorem drop_take_append_drop {α : Type*} (l : List α) {j n : ℕ} (h : j ≤ n) :
    List.drop j (List.take n l) ++ List.drop n l = List.drop j l := by
  rw [List.drop_take]
  have hh : List.drop n l = List.drop (n - j) (List.drop j l) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hh, List.take_append_drop]

/-- The set of paths of `E` with range vertex `w`. -/
def pathsTo (sr rg : Edg → V) (w : V) : Set (V × List Edg) :=
  {x | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 = w}

section Fin

variable {sr rg : Edg → V}

/-- **Finiteness of the paths into a finite piece.**  If `H` is a finite, predecessor-closed set
of vertices which receives only finitely many edges and admits a uniform bound on the length of
the paths into it, then there are only finitely many paths into `H`. -/
theorem finite_pathsInto {H : Set V} (hH : H.Finite) (hE : {e : Edg | rg e ∈ H}.Finite)
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    (N : ℕ) (hlen : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → k.length ≤ N) :
    {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite := by
  suffices h : ∀ n : ℕ,
      {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H ∧ x.2.length ≤ n}.Finite by
    refine (h N).subset ?_
    rintro ⟨u, m⟩ ⟨h1, h2⟩
    exact ⟨h1, h2, hlen u m h1 h2⟩
  intro n
  induction n with
  | zero =>
      refine Set.Finite.subset (hH.image (fun w => (w, ([] : List Edg)))) ?_
      rintro ⟨u, m⟩ ⟨h1, h2, h3⟩
      cases m with
      | nil => exact ⟨u, h2, rfl⟩
      | cons e m' => simp at h3
  | succ n ih =>
      refine Set.Finite.subset ((hH.image (fun w => (w, ([] : List Edg)))).union
        ((hE.prod ih).image (fun p : Edg × (V × List Edg) => (sr p.1, p.1 :: p.2.2)))) ?_
      rintro ⟨u, m⟩ ⟨h1, h2, h3⟩
      cases m with
      | nil => exact Or.inl ⟨u, h2, rfl⟩
      | cons e m' =>
          obtain ⟨rfl, hm'⟩ := h1
          have hrg : endp rg (rg e) m' ∈ H := h2
          refine Or.inr ⟨(e, (rg e, m')), ⟨hpred (rg e) m' hm' hrg, hm', hrg, ?_⟩, rfl⟩
          simpa using Nat.succ_le_succ_iff.1 h3

end Fin

/-! ### The subalgebra `B_H` -/

section Regular

open Pointwise

variable (K : Type uK) [Field K] [DecidableEq V] [DecidableEq Edg] (sr rg : Edg → V)

/-- The monomial operators `p q*` of the canonical representation whose range vertex lies in
`H`. -/
def monoSet (H : Set V) : Set (Module.End K (PMod K V Edg)) :=
  {T | ∃ x : PairIdx sr rg, x.rngv ∈ H ∧
    T = (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam (some x)}

/-- `A_H`: the `K`-span of the monomials with range vertex in `H`. -/
noncomputable def monoSpan (H : Set V) : Submodule K (Module.End K (PMod K V Edg)) :=
  Submodule.span K (monoSet K sr rg H)

/-- `B_H = K·1 + A_H`, as a `K`-submodule of `End_K(PMod K V Edg)`. -/
noncomputable def unitalSpan (H : Set V) : Submodule K (Module.End K (PMod K V Edg)) :=
  Submodule.span K (insert 1 (monoSet K sr rg H))

variable {K sr rg}

theorem mono_mem_monoSpan {H : Set V} {x : PairIdx sr rg} (hx : x.rngv ∈ H) :
    (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam (some x) ∈
      monoSpan K sr rg H :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem mono_mem_unitalSpan {H : Set V} {x : PairIdx sr rg} (hx : x.rngv ∈ H) :
    (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam (some x) ∈
      unitalSpan K sr rg H :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)

variable (K sr rg)

theorem one_mem_unitalSpan (H : Set V) :
    (1 : Module.End K (PMod K V Edg)) ∈ unitalSpan K sr rg H :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem monoSpan_le_unitalSpan (H : Set V) :
    monoSpan K sr rg H ≤ unitalSpan K sr rg H :=
  Submodule.span_mono (Set.subset_insert _ _)

variable {K sr rg}

theorem mul_mem_unitalSpan (H : Set V) {a b : Module.End K (PMod K V Edg)}
    (ha : a ∈ unitalSpan K sr rg H) (hb : b ∈ unitalSpan K sr rg H) :
    a * b ∈ unitalSpan K sr rg H := by
  have hgen : ∀ p ∈ insert (1 : Module.End K (PMod K V Edg)) (monoSet K sr rg H),
      ∀ q ∈ insert (1 : Module.End K (PMod K V Edg)) (monoSet K sr rg H),
      p * q ∈ unitalSpan K sr rg H := by
    rintro p (rfl | ⟨x, hx, rfl⟩) q (rfl | ⟨y, hy, rfl⟩)
    · rw [mul_one]; exact one_mem_unitalSpan K sr rg H
    · rw [one_mul]; exact mono_mem_unitalSpan (H := H) hy
    · rw [mul_one]; exact mono_mem_unitalSpan (H := H) hx
    · rcases (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam_mul_basisFam x y with
        h | ⟨z, hz, h⟩
      · rw [h]; exact Submodule.zero_mem _
      · refine (h ▸ mono_mem_unitalSpan (H := H) (x := z) ?_)
        rcases hz with h' | h' <;> rw [h'] <;> assumption
  have hle : unitalSpan K sr rg H * unitalSpan K sr rg H ≤ unitalSpan K sr rg H := by
    have heq : unitalSpan K sr rg H * unitalSpan K sr rg H
        = Submodule.span K (insert (1 : Module.End K (PMod K V Edg)) (monoSet K sr rg H) *
            insert (1 : Module.End K (PMod K V Edg)) (monoSet K sr rg H)) := by
      rw [unitalSpan, Submodule.span_mul_span]
    rw [heq, Submodule.span_le]
    rintro c ⟨p, hp, q, hq, rfl⟩
    exact hgen p hp q hq
  exact hle (Submodule.mul_mem_mul ha hb)

/-! ### How `B_H` acts on path basis vectors -/

/-- A monomial with range in a predecessor-closed `H` kills every basis vector whose source is
outside `H`. -/
theorem monoSpan_apply_eq_zero_of_notMem {H : Set V}
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    {T : Module.End K (PMod K V Edg)} (hT : T ∈ monoSpan K sr rg H) {u : V} (hu : u ∉ H)
    (m : List Edg) : T (Finsupp.single (u, m) (1 : K)) = 0 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨x, hx, rfl⟩ := hT
      rw [stdCK_basisFam_some_single, ite_eq_right]
      rintro ⟨rfl, hpre⟩
      exact hu (hpred x.u x.k x.isPath_k (x.rngv_eq_of_u ▸ hx))
  | zero => simp
  | add T₁ T₂ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul c T _ h => simp [h]

/-- **Truncation.**  An element of `B_H` acts on the basis vector of `(u, m)` through the longest
initial segment of `m` that stays inside `H`.  (No hypothesis that `(u, m)` is a path is needed:
if it is not, both sides vanish for a different reason.) -/
theorem apply_eq_mapDomain_take {H : Set V}
    {T : Module.End K (PMod K V Edg)} (hT : T ∈ unitalSpan K sr rg H)
    (u : V) (m : List Edg) :
    T (Finsupp.single (u, m) (1 : K))
      = Finsupp.mapDomain (fun y : V × List Edg => (y.1, y.2 ++ List.drop (truncLen rg H u m) m))
          (T (Finsupp.single (u, List.take (truncLen rg H u m) m) (1 : K))) := by
  set n := truncLen rg H u m with hn
  induction hT using Submodule.span_induction with
  | mem T hT =>
      rcases hT with rfl | ⟨x, hx, rfl⟩
      · simp [Finsupp.mapDomain_single, List.take_append_drop]
      · rw [stdCK_basisFam_some_single, stdCK_basisFam_some_single]
        by_cases hc : u = x.u ∧ x.k <+: m
        · obtain ⟨hu1, hpre⟩ := hc
          have hkm : x.k = List.take x.k.length m := List.prefix_iff_eq_take.1 hpre
          have hjlen : x.k.length ≤ m.length := hpre.length_le
          have hHj : endp rg u (List.take x.k.length m) ∈ H := by
            rw [← hkm, hu1]; exact x.rngv_eq_of_u ▸ hx
          have hjn : x.k.length ≤ n := le_truncLen hjlen hHj
          have hpre2 : x.k <+: List.take n m := by
            have h1 : List.take x.k.length (List.take n m) = x.k := by
              rw [List.take_take, Nat.min_eq_left hjn, ← hkm]
            exact h1 ▸ List.take_prefix _ _
          rw [ite_eq_left ⟨hu1, hpre⟩, ite_eq_left ⟨hu1, hpre2⟩, Finsupp.mapDomain_single]
          congr 2
          rw [List.append_assoc, drop_take_append_drop _ hjn]
        · have hc2 : ¬ (u = x.u ∧ x.k <+: List.take n m) := by
            rintro ⟨h1, h2⟩
            exact hc ⟨h1, h2.trans (List.take_prefix _ _)⟩
          rw [ite_eq_right hc, ite_eq_right hc2, Finsupp.mapDomain_zero]
  | zero => simp
  | add T₁ T₂ _ _ h₁ h₂ => simp [h₁, h₂, Finsupp.mapDomain_add]
  | smul c T _ h => simp [h, Finsupp.mapDomain_smul]

/-! ### Faithfulness of the action on the paths that stay inside `H` -/

/-- An element of the span of the monomial family which annihilates every **path** basis vector
is zero. -/
theorem eq_zero_of_mem_span_of_forall_path [Infinite V] {T : Module.End K (PMod K V Edg)}
    (hT : T ∈ Submodule.span K (Set.range
      (CKSys.basisFam (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg))))
    (h : ∀ (w : V) (m : List Edg), IsPath sr rg w m → T (Finsupp.single (w, m) (1 : K)) = 0) :
    T = 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hT
  have hc' : Finsupp.linearCombination K
      (CKSys.basisFam (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg)) c = T := by
    rw [Finsupp.linearCombination_apply]; exact hc
  have hz : c = 0 :=
    eq_zero_of_forall_path_apply c (fun w m hwm => by rw [hc']; exact h w m hwm)
  rw [← hc', hz, map_zero]

variable (K sr rg)

theorem unitalSpan_le_basisSpan (H : Set V) :
    unitalSpan K sr rg H ≤ Submodule.span K (Set.range
      (CKSys.basisFam (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg))) := by
  rw [unitalSpan, Submodule.span_le]
  rintro T (rfl | ⟨x, hx, rfl⟩)
  · exact Submodule.subset_span ⟨none, rfl⟩
  · exact Submodule.subset_span ⟨some x, rfl⟩

variable {K sr rg}

/-- **Faithfulness.**  An element of `B_H` which kills the basis vector of every path with range
in `H`, and also the basis vector of the trivial path at one vertex `u₀ ∉ H`, is zero. -/
theorem eq_zero_of_apply_eq_zero [Infinite V] {H : Set V}
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    {u₀ : V} (hu₀ : u₀ ∉ H)
    {T : Module.End K (PMod K V Edg)} (hT : T ∈ unitalSpan K sr rg H)
    (h1 : ∀ (w : V) (m : List Edg), IsPath sr rg w m → endp rg w m ∈ H →
      T (Finsupp.single (w, m) (1 : K)) = 0)
    (h2 : T (Finsupp.single (u₀, ([] : List Edg)) (1 : K)) = 0) : T = 0 := by
  obtain ⟨c, a, ha, rfl⟩ := Submodule.mem_span_insert.1 hT
  have ha' : a ∈ monoSpan K sr rg H := ha
  have hc0 : c = 0 := by
    have h3 := h2
    rw [LinearMap.add_apply, monoSpan_apply_eq_zero_of_notMem hpred ha' hu₀ [], add_zero] at h3
    have h4 := congrArg (fun z : PMod K V Edg => z (u₀, ([] : List Edg))) h3
    simpa using h4
  subst hc0
  simp only [zero_smul, zero_add] at h1 ⊢
  refine eq_zero_of_mem_span_of_forall_path
    (unitalSpan_le_basisSpan K sr rg H (monoSpan_le_unitalSpan K sr rg H ha')) ?_
  intro w m hwm
  by_cases hw : w ∈ H
  · rw [apply_eq_mapDomain_take (monoSpan_le_unitalSpan K sr rg H ha') w m]
    rw [h1 w _ ?_ (endp_take_truncLen_mem m hw), Finsupp.mapDomain_zero]
    have := List.take_append_drop (truncLen rg H w m) m
    exact (this ▸ hwm : IsPath sr rg w _).of_append_left
  · exact monoSpan_apply_eq_zero_of_notMem hpred ha' hw m

variable (K sr rg)

/-- The unital subring `B_H = K·1 + span_K {p q* : r(p) = r(q) ∈ H}` of `End_K(PMod K V Edg)`.
(It is a `K`-subalgebra, but Mathlib's `Ring` instance for a `Subalgebra` of `Module.End` is
blocked by the `Semiring`/`Ring` diamond on `Module.End`, so we record it as a `Subring`; the
`K`-linear structure is carried by `unitalSpan` throughout.) -/
noncomputable def cohnSub (H : Set V) : Subring (Module.End K (PMod K V Edg)) where
  carrier := unitalSpan K sr rg H
  one_mem' := one_mem_unitalSpan K sr rg H
  mul_mem' ha hb := mul_mem_unitalSpan H ha hb
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  neg_mem' {x} ha := by
    simp only [SetLike.mem_coe] at ha ⊢
    have h := Submodule.smul_mem (unitalSpan K sr rg H) (-1 : K) ha
    have hx : (-1 : K) • x = -x := by ext z; simp
    rwa [hx] at h

@[simp] theorem mem_cohnSub {H : Set V} {T : Module.End K (PMod K V Edg)} :
    T ∈ cohnSub K sr rg H ↔ T ∈ unitalSpan K sr rg H := Iff.rfl

variable {K sr rg}

/-! ### Simple `B_H`-submodules of the representation space -/

variable (K sr rg)

/-- The `B_H`-submodule of vectors supported on a `B_H`-stable set `Ts` of paths. -/
noncomputable def suppMod (H : Set V) (Ts : Set (V × List Edg))
    (hst : ∀ T ∈ unitalSpan K sr rg H, ∀ z ∈ Finsupp.supported K K Ts,
      T z ∈ Finsupp.supported K K Ts) :
    Submodule ↥(cohnSub K sr rg H) (PMod K V Edg) where
  carrier := Finsupp.supported K K Ts
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  smul_mem' T z hz := hst T T.property z hz

@[simp] theorem mem_suppMod {H : Set V} {Ts : Set (V × List Edg)} {hst} {z : PMod K V Edg} :
    z ∈ suppMod K sr rg H Ts hst ↔ z ∈ Finsupp.supported K K Ts := Iff.rfl

variable {K sr rg}

/-- `K`-scalars act on any `B_H`-submodule, through the element `c • 1` of `B_H`. -/
theorem smul_mem_of_mem {H : Set V} (q : Submodule ↥(cohnSub K sr rg H) (PMod K V Edg)) (c : K)
    {z : PMod K V Edg} (hz : z ∈ q) : c • z ∈ q :=
  q.smul_mem ⟨c • 1, Submodule.smul_mem _ c (one_mem_unitalSpan K sr rg H)⟩ hz

omit [DecidableEq V] [DecidableEq Edg] in
/-- To check that an operator preserves `Finsupp.supported`, it is enough to check it on the
basis vectors. -/
theorem apply_mem_supported {Ts : Set (V × List Edg)} (T : Module.End K (PMod K V Edg))
    (h : ∀ y ∈ Ts, T (Finsupp.single y (1 : K)) ∈ Finsupp.supported K K Ts)
    {z : PMod K V Edg} (hz : z ∈ Finsupp.supported K K Ts) :
    T z ∈ Finsupp.supported K K Ts := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hy1 : Finsupp.single y (z y) = (z y) • Finsupp.single y (1 : K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hy1, map_smul]
  exact Submodule.smul_mem _ _ (h y ((Finsupp.mem_supported K z).1 hz (Finset.mem_coe.2 hy)))

/-- Stability of `Finsupp.supported Ts` under `B_H`, reduced to the monomial generators. -/
theorem unitalSpan_apply_mem_supported {H : Set V} {Ts : Set (V × List Edg)}
    (hgen : ∀ x : PairIdx sr rg, x.rngv ∈ H → ∀ y ∈ Ts,
      (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam (some x)
        (Finsupp.single y (1 : K)) ∈ Finsupp.supported K K Ts) :
    ∀ T ∈ unitalSpan K sr rg H, ∀ z ∈ Finsupp.supported K K Ts,
      T z ∈ Finsupp.supported K K Ts := by
  intro T hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
      rcases hT with rfl | ⟨x, hx, rfl⟩
      · intro z hz; simpa using hz
      · exact fun z hz => apply_mem_supported _ (hgen x hx) hz
  | zero => intro z _; simp
  | add T₁ T₂ _ _ h₁ h₂ =>
      intro z hz
      rw [LinearMap.add_apply]
      exact Submodule.add_mem _ (h₁ z hz) (h₂ z hz)
  | smul c T _ h =>
      intro z hz
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (h z hz)

/-- **Atomicity criterion.**  A `B_H`-submodule of supported vectors is simple as soon as some
basis vector `x₀` can be produced from every nonzero element, and every basis vector can be
produced from `x₀`. -/
theorem isAtom_suppMod {H : Set V} {Ts : Set (V × List Edg)} {hst}
    {x₀ : V × List Edg} (hx₀ : x₀ ∈ Ts)
    (h3 : ∀ z ∈ Finsupp.supported K K Ts, z ≠ 0 →
      ∃ T ∈ unitalSpan K sr rg H, ∃ c : K, c ≠ 0 ∧ T z = Finsupp.single x₀ c)
    (h4 : ∀ y ∈ Ts, ∃ T ∈ unitalSpan K sr rg H,
      T (Finsupp.single x₀ (1 : K)) = Finsupp.single y (1 : K)) :
    IsAtom (suppMod K sr rg H Ts hst) := by
  have hbase : ∀ y ∈ Ts, Finsupp.single y (1 : K) ∈ Finsupp.supported K K Ts := by
    intro y hy
    rw [Finsupp.mem_supported]
    intro p hp
    rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hp) with rfl
    exact hy
  constructor
  · intro hbot
    have h1 : Finsupp.single x₀ (1 : K) ∈ suppMod K sr rg H Ts hst := hbase x₀ hx₀
    rw [hbot, Submodule.mem_bot] at h1
    exact (Finsupp.single_ne_zero.2 (one_ne_zero)) h1
  · intro q hq
    by_contra hq0
    obtain ⟨z, hzq, hz0⟩ := (Submodule.ne_bot_iff q).1 hq0
    have hzs : z ∈ Finsupp.supported K K Ts := hq.le hzq
    obtain ⟨T, hT, c, hc0, hTz⟩ := h3 z hzs hz0
    have h5 : Finsupp.single x₀ c ∈ q := hTz ▸ q.smul_mem ⟨T, hT⟩ hzq
    have h6 : Finsupp.single x₀ (1 : K) ∈ q := by
      have h7 := smul_mem_of_mem q c⁻¹ h5
      rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hc0] at h7
    have hle : suppMod K sr rg H Ts hst ≤ q := by
      intro y hy
      have hy2 : y = ∑ p ∈ y.support, Finsupp.single p (y p) := (Finsupp.sum_single y).symm
      rw [hy2]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hpTs : p ∈ Ts := (Finsupp.mem_supported K y).1 hy (Finset.mem_coe.2 hp)
      obtain ⟨T', hT', hTp⟩ := h4 p hpTs
      have h8 : Finsupp.single p (1 : K) ∈ q := hTp ▸ q.smul_mem ⟨T', hT'⟩ h6
      have h9 := smul_mem_of_mem q (y p) h8
      rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h9
    exact absurd (le_antisymm hq.le hle) (ne_of_lt hq)

/-! ### The two families of simple modules -/

variable (K sr rg)

/-- `M_w`: the `B_H`-submodule of the representation space spanned by the basis vectors of the
paths with range `w`. -/
noncomputable def rangeMod (H : Set V) (w : V) : Submodule ↥(cohnSub K sr rg H) (PMod K V Edg) :=
  suppMod K sr rg H (pathsTo sr rg w) (by
    refine unitalSpan_apply_mem_supported (H := H) ?_
    rintro x - ⟨u, m⟩ ⟨hm, hend⟩
    rw [Finsupp.mem_supported]
    intro p hp
    obtain ⟨hp1, hp2⟩ := support_basisFam_single (some x) hm (Finset.mem_coe.1 hp)
    exact ⟨hp1, by rw [hp2, hend]⟩)

/-- `K·δ_{(u₀,[])}`: the one-dimensional `B_H`-module at a vertex `u₀ ∉ H`, on which `B_H` acts
through its augmentation. -/
noncomputable def lineMod (H : Set V)
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    (u₀ : V) (hu₀ : u₀ ∉ H) : Submodule ↥(cohnSub K sr rg H) (PMod K V Edg) :=
  suppMod K sr rg H {((u₀, ([] : List Edg)) : V × List Edg)} (by
    refine unitalSpan_apply_mem_supported (H := H) ?_
    rintro x hx y rfl
    rw [monoSpan_apply_eq_zero_of_notMem hpred (mono_mem_monoSpan hx) hu₀ []]
    exact Submodule.zero_mem _)

variable {K sr rg}

theorem isAtom_rangeMod {H : Set V} {w : V} (hw : w ∈ H) : IsAtom (rangeMod K sr rg H w) := by
  refine isAtom_suppMod (x₀ := (w, ([] : List Edg))) ⟨trivial, rfl⟩ ?_ ?_
  · intro z hz hz0
    obtain ⟨y₁, hy₁, hmax⟩ := Finset.exists_max_image z.support (fun y => y.2.length)
      (Finsupp.support_nonempty_iff.2 hz0)
    obtain ⟨v, n⟩ := y₁
    obtain ⟨hpath, hend⟩ :=
      (Finsupp.mem_supported K z).1 hz (Finset.mem_coe.2 hy₁)
    have hred : (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).pths v n z
        = Finsupp.single (endp rg v n, []) (z (v, n)) := by
      refine pths_apply_of_maximal hpath hy₁ ?_
      rintro ⟨y1, y2⟩ hy hy1 hpre
      have hlen : y2.length ≤ n.length := hmax _ hy
      have hn : n = y2 := hpre.sublist.eq_of_length_le hlen
      subst hn
      simp_all
    refine ⟨(stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam
        (some ⟨w, [], v, n, trivial, hpath, by simpa using hend.symm⟩),
      mono_mem_unitalSpan (H := H) (by simpa [PairIdx.rngv] using hw), z (v, n),
      Finsupp.mem_support_iff.1 hy₁, ?_⟩
    have hop : (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam
        (some ⟨w, [], v, n, trivial, hpath, by simpa using hend.symm⟩)
        = (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).pths v n := by
      change (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).pth w []
          * (stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).pths v n = _
      rw [CKSys.pth_nil, ← hend, CKSys.pv_endp_mul_pths]
    rw [hop, hred, hend]
  · rintro ⟨u, m⟩ ⟨hm, hend⟩
    refine ⟨(stdCK : CKSys (Module.End K (PMod K V Edg)) sr rg).basisFam
        (some ⟨u, m, w, [], hm, trivial, by simpa using hend⟩),
      mono_mem_unitalSpan (H := H) (by simpa [PairIdx.rngv, hend] using hw), ?_⟩
    rw [stdCK_basisFam_some_single]
    simp

theorem isAtom_lineMod {H : Set V}
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    {u₀ : V} (hu₀ : u₀ ∉ H) : IsAtom (lineMod K sr rg H hpred u₀ hu₀) := by
  refine isAtom_suppMod (x₀ := (u₀, ([] : List Edg))) rfl ?_ ?_
  · intro z hz hz0
    have hsub : z.support ⊆ {((u₀, ([] : List Edg)) : V × List Edg)} := by
      intro p hp
      exact Finset.mem_singleton.2 ((Finsupp.mem_supported K z).1 hz (Finset.mem_coe.2 hp))
    have hzeq : z = Finsupp.single ((u₀, ([] : List Edg)) : V × List Edg)
        (z (u₀, ([] : List Edg))) := Finsupp.eq_single_iff.2 ⟨hsub, rfl⟩
    refine ⟨1, one_mem_unitalSpan K sr rg H, z (u₀, ([] : List Edg)), ?_, ?_⟩
    · intro h0
      rw [h0, Finsupp.single_zero] at hzeq
      exact hz0 hzeq
    · simpa using hzeq
  · rintro y rfl
    exact ⟨1, one_mem_unitalSpan K sr rg H, by simp⟩

/-! ### `B_H` is a semisimple ring -/

theorem isSemisimpleRing_cohnSub [Infinite V] {H : Set V}
    (hpred : ∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H)
    (hfin : {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite)
    {u₀ : V} (hu₀ : u₀ ∉ H) :
    IsSemisimpleRing ↥(cohnSub K sr rg H) := by
  classical
  have : Finite {x : V × List Edg // IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H} :=
    hfin.to_subtype
  set ι := Option {x : V × List Edg // IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H} with hι
  set P : ι → Submodule ↥(cohnSub K sr rg H) (PMod K V Edg) := fun i =>
    Option.elim i (lineMod K sr rg H hpred u₀ hu₀)
      (fun x => rangeMod K sr rg H (endp rg x.val.1 x.val.2)) with hP
  set vec : ι → PMod K V Edg := fun i =>
    Option.elim i (Finsupp.single (u₀, ([] : List Edg)) (1 : K))
      (fun x => Finsupp.single x.val (1 : K)) with hvecdef
  have hvec : ∀ i, vec i ∈ P i := by
    intro i
    cases i with
    | none =>
        change Finsupp.single (u₀, ([] : List Edg)) (1 : K) ∈ Finsupp.supported K K _
        rw [Finsupp.mem_supported]
        intro p hp
        rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hp) with rfl
        rfl
    | some x =>
        change Finsupp.single x.val (1 : K) ∈ Finsupp.supported K K _
        rw [Finsupp.mem_supported]
        intro p hp
        rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hp) with rfl
        exact ⟨x.property.1, rfl⟩
  have hsimp : ∀ i, IsSimpleModule ↥(cohnSub K sr rg H) ↥(P i) := by
    intro i
    cases i with
    | none => exact isSimpleModule_iff_isAtom.2 (isAtom_lineMod hpred hu₀)
    | some x => exact isSimpleModule_iff_isAtom.2 (isAtom_rangeMod x.property.2)
  set f : ↥(cohnSub K sr rg H) →ₗ[↥(cohnSub K sr rg H)] (Π i, ↥(P i)) :=
    LinearMap.pi (fun i => LinearMap.codRestrict (P i)
      (LinearMap.toSpanSingleton ↥(cohnSub K sr rg H) (PMod K V Edg) (vec i))
      (fun T => (P i).smul_mem T (hvec i))) with hf
  have hinj : Function.Injective f := by
    intro T₁ T₂ h
    have h1 : ∀ i : ι,
        ((T₁ : Module.End K (PMod K V Edg)) - (T₂ : Module.End K (PMod K V Edg))) (vec i) = 0 := by
      intro i
      have h2 : (T₁ : Module.End K (PMod K V Edg)) (vec i)
          = (T₂ : Module.End K (PMod K V Edg)) (vec i) :=
        congrArg Subtype.val (congrFun h i)
      rw [LinearMap.sub_apply, h2, sub_self]
    have hD : ((T₁ : Module.End K (PMod K V Edg)) - (T₂ : Module.End K (PMod K V Edg)))
        ∈ unitalSpan K sr rg H := sub_mem T₁.property T₂.property
    have h3 : (T₁ : Module.End K (PMod K V Edg)) - (T₂ : Module.End K (PMod K V Edg)) = 0 := by
      refine eq_zero_of_apply_eq_zero hpred hu₀ hD ?_ (h1 none)
      intro w m hwm hend
      exact h1 (some ⟨(w, m), hwm, hend⟩)
    exact Subtype.ext (sub_eq_zero.1 h3)
  exact IsSemisimpleModule.of_injective (M := ∀ i : ι, ↥(P i)) (N := ↥(cohnSub K sr rg H)) f hinj

/-! ### The main theorem -/

variable {A : Type uA} [Ring A] [Algebra K A]

theorem exists_preimage_of_mem_unitalSpan (S : CKSys A sr rg)
    (Φ : A →ₐ[K] Module.End K (PMod K V Edg))
    (hv : ∀ v, Φ (S.pv v) = stdV K v) (he : ∀ e, Φ (S.pe e) = stdE K sr rg e)
    (hs : ∀ e, Φ (S.ps e) = stdS K sr rg e) {H : Set V}
    {T : Module.End K (PMod K V Edg)} (hT : T ∈ unitalSpan K sr rg H) :
    ∃ b : A, Φ b = T := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      rcases hT with rfl | ⟨x, hx, rfl⟩
      · exact ⟨1, map_one Φ⟩
      · refine ⟨S.basisFam (some x), ?_⟩
        exact congrFun (ckHom_comp_basisFam S Φ hv he hs) (some x)
  | zero => exact ⟨0, map_zero Φ⟩
  | add T₁ T₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, hb₁⟩ := h₁
      obtain ⟨b₂, hb₂⟩ := h₂
      exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂]⟩
  | smul c T _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨c • b, by rw [map_smul, hb]⟩

/-- **A Cohn path algebra whose graph has only finitely many paths into any "predecessor-closed
finite piece" is von Neumann regular.**

The hypothesis `hH` says: every finite set of vertices is contained in a set `H` of vertices which
is finite, closed under predecessors, and reached by only finitely many paths.  (The last
condition forces the graph to be acyclic.)  This is Abrams–Rangaswamy's theorem that `L_K(E)` is
von Neumann regular for acyclic `E`, in the form needed for the graphs `E_{F(X)}` of
Abrams–Bell–Rangaswamy. -/
theorem isVonNeumannRegular_of_finitePaths [Infinite V]
    (S : CKSys A sr rg) (Φ : A →ₐ[K] Module.End K (PMod K V Edg))
    (hv : ∀ v, Φ (S.pv v) = stdV K v) (he : ∀ e, Φ (S.pe e) = stdE K sr rg e)
    (hs : ∀ e, Φ (S.ps e) = stdS K sr rg e)
    (hgen : Algebra.adjoin K (Set.range S.pv ∪ Set.range S.pe ∪ Set.range S.ps) = ⊤)
    (hH : ∀ F : Finset V, ∃ H : Set V, (↑F ⊆ H) ∧ H.Finite ∧
      (∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H) ∧
      {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite) :
    IsVonNeumannRegular A := by
  classical
  intro a
  obtain ⟨c, hc⟩ := exists_finsupp_of_ckHom S Φ hv he hs hgen a
  obtain ⟨H, hFH, hHfin, hpred, hpathfin⟩ :=
    hH (c.support.biUnion (fun i => Option.elim i (∅ : Finset V) (fun x => {x.rngv})))
  obtain ⟨u₀, hu₀⟩ := (hHfin.infinite_compl).nonempty
  have := isSemisimpleRing_cohnSub (K := K) hpred hpathfin hu₀
  have hmem : Φ a ∈ cohnSub K sr rg H := by
    rw [hc, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    cases i with
    | none => exact one_mem_unitalSpan K sr rg H
    | some x =>
        refine mono_mem_unitalSpan (H := H) (hFH ?_)
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨some x, hi, by simp⟩)
  obtain ⟨y, hy⟩ :=
    isVonNeumannRegular_of_isSemisimpleRing ↥(cohnSub K sr rg H) ⟨Φ a, hmem⟩
  have hy' : Φ a = Φ a * (y : Module.End K (PMod K V Edg)) * Φ a := by
    simpa using congrArg Subtype.val hy
  obtain ⟨b, hb⟩ := exists_preimage_of_mem_unitalSpan S Φ hv he hs y.property
  refine ⟨b, ?_⟩
  apply injective_of_ckHom S Φ hv he hs hgen
  rw [map_mul, map_mul, hb]
  exact hy'

end Regular

end CohnPath
end DartLean
