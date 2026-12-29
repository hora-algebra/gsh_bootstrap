module

public import GSH.Mixed.Geom.Timeline

@[expose] public section

/-! The same strictly increasing signals are used for delayed
tiling and for sites. Prefix and suffix arguments concern the full
ordered lists, not just a set of recognized local windows. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider
open scoped Classical
noncomputable section

namespace Ordered
variable {u v w z : List Int} {x y : Int}

theorem ext (a : u.Pairwise (· < ·)) (b : v.Pairwise (· < ·))
    (same : ∀ i : Int, i ∈ u ↔ i ∈ v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y v => have := (same y).mpr (by simp); contradiction
  | cons x u ih =>
    cases v with
    | nil => have := (same x).mp (by simp); contradiction
    | cons y v =>
      obtain ⟨l,t⟩ := List.pairwise_cons.mp a
      obtain ⟨r,s⟩ := List.pairwise_cons.mp b
      have eq : x=y := by
        by_cases eq : x=y
        · exact eq
        have xb := (List.mem_cons.mp ((same x).mp (by simp))).resolve_left eq
        have ya := (List.mem_cons.mp ((same y).mpr (by simp))).resolve_left (Ne.symm eq)
        have := l y ya
        have := r x xb
        omega
      subst y
      refine congrArg (List.cons x) (ih t s ?_)
      intro i
      by_cases e : i=x
      · subst i
        exact ⟨fun h => (Int.lt_irrefl _ (l _ h)).elim,
          fun h => (Int.lt_irrefl _ (r _ h)).elim⟩
      · simpa [e] using same i

theorem before (a : (u++x::w).Pairwise (· < ·)) (h : y ∈ u) : y<x :=
  (List.pairwise_append.mp a).2.2 y h x (by simp)

theorem earlier (a : (u++x::w).Pairwise (· < ·))
    (h : y ∈ u++x::w) (lt : y<x) : y ∈ u := by
  rcases List.mem_append.mp h with l | r
  · exact l
  rcases List.mem_cons.mp r with e|mem
  · omega
  have := (List.pairwise_cons.mp (List.pairwise_append.mp a).2.1).1 y mem
  omega

theorem same_prefix (a : (u++x::w).Pairwise (· < ·)) (b : (v++x::z).Pairwise (· < ·))
    (same : ∀ i : Int, i<x → (i ∈ u++x::w ↔ i ∈ v++x::z)) : u=v := by
  apply ext (List.pairwise_append.mp a).1 (List.pairwise_append.mp b).1
  intro i
  exact ⟨fun h => earlier b ((same _ (before a h)).mp (List.mem_append_left _ h)) (before a h),
    fun h => earlier a ((same _ (before b h)).mpr (List.mem_append_left _ h)) (before b h)⟩

theorem common (a : u.Pairwise (· < ·)) (b : v.Pairwise (· < ·)) (k : x ∈ u)
    (same : ∀ i : Int, i≤x → (i ∈ u ↔ i ∈ v)) :
    ∃ l r t : List Int, u=l++x::r ∧ v=l++x::t := by
  have x' := (same x (Int.le_refl _)).mp k
  obtain ⟨l,r,rfl⟩ := List.append_of_mem k
  obtain ⟨m,t,rfl⟩ := List.append_of_mem x'
  have := same_prefix a b (fun i lo => same i (Int.le_of_lt lo))
  subst m
  exact ⟨l,r,t,rfl,rfl⟩

theorem filter_eq (a : u.Pairwise (· < ·)) (b : v.Pairwise (· < ·))
    (same : ∀ i : Int, x<i → (i ∈ u ↔ i ∈ v)) :
    u.filter (fun i => decide (x<i)) = v.filter (fun i => decide (x<i)) := by
  apply ext (a.filter _) (b.filter _)
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨(same i h.2).mp h.1,h.2⟩,fun h => ⟨(same i h.2).mpr h.1,h.2⟩⟩
end Ordered

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t : Tape α M D g.d} {C : Code α M}
  {x i z : Nat}

def ticks (s : GSH.Sites.Scale) (C : Code α M) (f : Nat → Decorated α M) (n : Nat) :
    List Int :=
  ((List.range (n+1)).filter (fun z => decide (GSH.Sites.Minima.active s C f (n+1) z))).map
    (fun z : Nat => (z:Int))

theorem ticks_order (s : GSH.Sites.Scale) (C : Code α M) (f : Nat → Decorated α M) (n : Nat) :
    (ticks s C f n).Pairwise (· < ·) := by
  exact ((List.pairwise_lt_range (n:=n+1)).filter _).map _ (by intros; omega)

theorem ticks_eq (s : GSH.Sites.Scale) (C : Code α M)
    (f : Nat → Decorated α M) (n z : Nat) :
    (z:Int) ∈ ticks s C f n ↔ GSH.Sites.Minima.active s C f (n+1) z := by
  simp only [ticks,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Int.ofNat_inj]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl⟩
    exact h
  · intro h
    exact ⟨z,⟨by have := h.1; omega,h⟩,rfl⟩

namespace Timeline
variable (A : Timeline T R s C L D)

def marks : List Int := ticks s C A.observed (Tape.letters A.text).length

theorem sorted : A.marks.Pairwise (· < ·) := ticks_order _ _ _ _

theorem marked (x : Nat) : (x:Int) ∈ A.marks ↔ A.chart.signal x := ticks_eq _ _ _ _ x

theorem natural {y : Int} (h : y ∈ A.marks) :
    ∃ z : Nat, y=z ∧ A.chart.signal z := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨z,rfl,of_decide_eq_true (List.mem_filter.mp hz).2⟩

theorem spaced {x y : Int} (a : x ∈ A.marks) (b : y ∈ A.marks) (lt : x<y) :
    x+s.g ≤ y := by
  obtain ⟨u,rfl,h⟩ := A.natural a
  obtain ⟨v,rfl,k⟩ := A.natural b
  have := A.signals.spacing u v (by omega) h k
  omega

end Timeline
end
end GSH.Mixed.Geom
