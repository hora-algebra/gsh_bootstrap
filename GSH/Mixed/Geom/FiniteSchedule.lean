module

public import GSH.Mixed.Geom.Menu

@[expose] public section

/-!
The finite schedule as a literal sorted list of coordinates.
Cost is measured in integral ticks throughout.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
open scoped Classical
noncomputable section
variable {P : Line} {x y p t a n i δ g : Nat}

theorem which (h : P.Measured δ g) (initial : P.site a)
    (item : (P.menu δ a)[i]?=some x) :
    P.Visible δ a x ∧ P.slot δ a x=i+1 := by
  have v := (P.in_menu δ a x).mp (List.mem_of_getElem? item)
  have nd : (P.menu δ a).Nodup := (P.menu_sorted δ a).imp (fun lt => Nat.ne_of_lt lt)
  have indexInRange := (List.getElem?_eq_some_iff.mp item).choose
  have eq := (List.Nodup.getElem?_inj indexInRange nd).mp
    (item.trans (v.item h initial).symm)
  exact ⟨v,by rw [eq,slot]; omega⟩

theorem menu_limit (h : P.Measured δ g) (t : Nat) :
    (P.menu δ (P.pick t)).length ≤ (301*δ)/g+2 := by
  let l := P.menu δ (P.pick t)
  by_cases pos : 0<l.length
  · have lt : l.length-1<l.length := by omega
    have get : (P.menu δ (P.pick t))[l.length-1]?=some l[l.length-1] :=
      List.getElem?_eq_getElem lt
    have visit := (P.in_menu _ _ _).mp (List.mem_of_getElem? get)
    have initial : P.site (P.pick t) :=
      (search _ _ _).yes (Nat.lt_of_le_of_lt visit.after visit.live)
    have eq := (which h initial get).2
    have cap := visit.rank_bounds h
    change l.length ≤ _
    omega
  · exact Nat.le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)

variable (P)

def book (δ : Nat) : List (Nat × Int) := P.sites.map fun x => (x,(P.clock δ x:Int))

theorem rows (δ : Nat) (x : Nat) (c : Int) : (x,c) ∈ P.book δ ↔
    x < P.bound ∧ P.site x ∧ c=P.clock δ x := by
  simp only [book,List.mem_map,Prod.mk.injEq,in_sites]
  constructor
  · rintro ⟨_,⟨live,f⟩,rfl,rfl⟩
    exact ⟨live,f,rfl⟩
  · rintro ⟨live,f,rfl⟩
    exact ⟨_,⟨live,f⟩,rfl,rfl⟩

theorem increasing (h : P.Measured δ g) :
    (P.book δ).Pairwise (fun x y => x.1+g ≤ y.1 ∧ x.2+(g:Int) ≤ y.2) := by
  rw [book,List.pairwise_map]
  apply P.sites_sorted.imp_of_mem
  intro x y old now o
  have a := (P.in_sites _).mp old
  have b := (P.in_sites _).mp now
  have := h.gap o b.1 a.2 b.2
  exact ⟨h.spaced x y o b.1 a.2 b.2,by dsimp; omega⟩

end
end GSH.Recall.Line

namespace GSH.Mixed.Geom.Timeline
open GSH.Avoider GSH.Recall
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {p c θ x : Nat}

def schedule (A : Timeline T R s C L D) := A.line.book s.δ

theorem sorted_sites (A : Timeline T R s C L D) :
    A.schedule.Pairwise (fun x y => x.1+s.g ≤ y.1 ∧ x.2+(s.g:Int) ≤ y.2) :=
  A.line.increasing A.metric

def entries (A : Timeline T R s C L D) (c θ : Nat) := A.line.menu s.δ (A.offer c θ)

theorem entry_bound (A : Timeline T R s C L D) (c θ : Nat) :
    (A.entries c θ).length ≤ (301*s.δ)/s.g+2 :=
  Line.menu_limit A.metric _

theorem Arrival.item (h : A.Arrival p c θ x) :
    (A.entries c θ)[A.ordinal c θ x - 1]?=some x := h.visible.item A.metric h.at_site

end
end GSH.Mixed.Geom.Timeline
