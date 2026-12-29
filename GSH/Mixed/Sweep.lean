module

public import GSH.Mixed.Marked

@[expose] public section

/-!
Ordered signal lists with a regular mark predicate. At a
letter gap take the first member strictly beyond a fixed
look-ahead. A test there can itself observe another mark.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D V : Type} {d : Nat} {g : RawScale} {s : GSH.Sites.Scale}

structure Sweep (α M D : Type) (d : Nat) where
  points : Tape α M D d → List Int
  order : ∀ t, (points t).Pairwise (· < ·)
  nat : ∀ t z, z∈points t → 0≤z ∧ z≤headAt t
  regular : Probe (fun t z => (z:Int) ∈ points t)

namespace Sweep

def marks (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (C : Code α M) (ha : Listed α) (hm : Listed M) : Sweep α M D g.d where
  points t := ticks s C (observed T R t) (headAt t)
  order _ := ticks_order _ _ _ _
  nat := by
    intro t z h
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp (List.mem_filter.mp b).1
    omega
  regular := by
    apply (((Probe.pos.add (61*s.g)).two
      ((Probe.observed T ha hm R).future s C) And)).iff
    intro t i
    rw [ticks_eq]
    exact and_congr (by unfold headAt;omega) Iff.rfl

theorem spacing (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (C : Code α M) (ha : Listed α) (hm : Listed M)
    (t : Tape α M D g.d) {x y : Int}
    (a : x ∈ (marks T R s C ha hm).points t)
    (b : y ∈ (marks T R s C ha hm).points t) (e : x<y) :
    x+s.g≤y := by

  have h := (marks T R s C ha hm).nat t x a
  have k := (marks T R s C ha hm).nat t y b
  have u : (x.toNat:Int)=x := by omega
  have v : (y.toNat:Int)=y := by omega
  rw [←u] at a
  rw [←v] at b
  have := GSH.Sites.Minima.front_gap C (show x.toNat<y.toNat by omega)
    ((ticks_eq _ _ _ _ _).mp a).2 ((ticks_eq _ _ _ _ _).mp b).2
  omega

variable (S : Sweep α M D d) (k : Nat)

def future (t : Tape α M D d) (x : Nat) :=
  (S.points t).filter (fun z => decide ((x:Int)+k<z))

theorem order_future (t : Tape α M D d) (x : Nat) :
    (S.future k t x).Pairwise (· < ·) := (S.order t).filter _

theorem mem {t : Tape α M D d} {x : Nat} {z : Int} :
    z ∈ S.future k t x ↔ z ∈ S.points t ∧ (x:Int)+k<z := by
  simp [future]

def Lead := Arc.First (fun t i j => (j:Int) ∈ S.points t ∧ i+k<j)

theorem lead : Arc (S.Lead k) := by
  apply Arc.first
  exact (Arc.right S.regular).two (Arc.limit (k+1)) And

theorem first_iff (t : Tape α M D d) (x z : Nat) :
    S.Lead k t x z ↔ ∃ r, S.future k t x=(z:Int)::r := by
  have sorted := S.order_future k t x
  constructor
  · rintro ⟨⟨m,l⟩,no⟩
    have mem := (S.mem k (x:=x)).mpr ⟨m,by omega⟩

    cases e : S.future k t x with
    | nil => rw [e] at mem;contradiction
    | cons y r =>
      rw [e] at mem sorted
      obtain a|a := List.mem_cons.mp mem
      · exact ⟨r,by rw [a]⟩
      have := (List.pairwise_cons.mp sorted).1 _ a
      obtain ⟨n,l⟩ := (S.mem k (t:=t) (x:=x) (z:=y)).mp (by rw [e];simp)
      have : (y.toNat:Int) = y := by omega
      exact False.elim (no ⟨y.toNat,by omega,by omega,by rw [this];exact n,by omega⟩)
  · rintro ⟨r,e⟩
    obtain ⟨m,l⟩ := (S.mem k (t:=t) (x:=x) (z:=z)).mp (by rw [e];simp)
    refine ⟨⟨m,by omega⟩,?_⟩
    rintro ⟨i,_,v,m,n⟩
    have mem := (S.mem k (x:=x)).mpr ⟨m,by omega⟩
    rw [e] at sorted mem
    have := (List.pairwise_cons.mp sorted).1 _ ((List.mem_cons.mp mem).resolve_left (by omega))
    omega

theorem tail {t : Tape α M D d} {x : Nat} {z : Int} {r : List Int}
    (e : S.future k t x=z::r) : r=S.future 0 t z.toNat := by
  have sorted := S.order_future k t x
  rw [e] at sorted
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
  obtain ⟨_,l⟩ := (S.mem k (t:=t) (x:=x) (z:=z)).mp (by rw [e];simp)

  apply Geom.Ordered.ext rest (S.order_future _ _ _)
  intro i
  rw [S.mem]
  constructor
  · intro h
    have := first _ h
    exact ⟨((S.mem k (x:=x) (t:=t) (z:=i)).mp (by rw [e];exact List.mem_cons_of_mem _ h)).1,
      by omega⟩
  · rintro ⟨h,m⟩
    have mem := (S.mem k (x:=x)).mpr ⟨h,by omega⟩
    rw [e] at mem
    exact (List.mem_cons.mp mem).resolve_left (by omega)

def read {Z : Type} (f : Tape α M D d → Nat → Nat → Z)
    (t : Tape α M D d) (i : Nat) :=
  (S.future k t i).head?.map (fun z => f t i z.toNat)

theorem reader {Z : Type} {f : Tape α M D d → Nat → Nat → Z} (h : Arc f) :
    Marked (S.read k f) := by
  apply Marked.dynamic (S.lead k) h
  intro t x y _
  unfold read
  constructor
  · cases e : S.future k t x with
    | nil => simp
    | cons z r =>
      intro v
      obtain ⟨m,l⟩ := (S.mem k (t:=t) (x:=x) (z:=z)).mp (by rw [e];simp)
      have u := S.nat t z m
      exact ⟨z.toNat,by omega,by omega,(S.first_iff k _ _ _).mpr ⟨r,by rw [e];congr;omega⟩,
        by simpa using v⟩
  · rintro ⟨j,_,_,p,rfl⟩
    obtain ⟨r,e⟩ := (S.first_iff k _ _ _).mp p
    simp [e]
end Sweep
end
end GSH.Mixed.Cold

