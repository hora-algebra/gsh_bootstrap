module

public import GSH.Mixed.Geom.SharedSites

@[expose] public section

/-!
A true common tape suffix gives the shield automatically.
For a recipient which may have a hidden compulsory post one
instead supplies a Shield as proved in SharedSites. Either
suffices to read all visible ranks, orbit targets, and names.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

theorem shared_suffix {X : Timeline T R s C L D}
    (same : Tape.Together A.text X.text a b k) (short : 2*k≤s.R)
    (left : a≤A.stop) (right : b≤X.stop) (stop : A.stop+b=X.stop+a) :
    Shield A X a b := by
  have := A.space.align
  have := A.space.room
  refine ⟨⟨left,right,stop,same.lengths.2.2,fun _ _ => same.signal T R.letter (by omega)⟩,?_,?_⟩
  · intro i _ _ U
    obtain ⟨V',_,_,_,_,samePos,sameBit⟩ := same.port (i:=i) (by omega) U
    exact Or.inl ⟨V',samePos,sameBit⟩
  · intro i _ _ U
    obtain ⟨V',_,_,_,_,samePos,sameBit⟩ := same.symm.port (i:=i) (by omega) U
    exact Or.inl ⟨V',samePos,sameBit⟩

section Relative
variable (right : (A.line.suffix a).Right (B.line.suffix b) t)
  (left : a≤A.stop) (other : b≤B.stop)

def ReadAt (A : Timeline T R s C L D) (a t i : Nat) :=
  A.line.Visible s.δ (A.line.pick (a+t)) (a+i)

def RankAt (A : Timeline T R s C L D) (a t i : Nat) :=
  A.line.slot s.δ (A.line.pick (a+t)) (a+i)

theorem read_suffix (e : a≤A.stop) :
    ReadAt A a t i ↔ (A.line.suffix a).Visible s.δ ((A.line.suffix a).pick t) i := by
  rw [ReadAt,Line.pick_suffix (P:=A.line) e,Line.visible_suffix (P:=A.line) e]

theorem rank_suffix (e : a≤A.stop) (v : ReadAt A a t i) :
    RankAt A a t i=(A.line.suffix a).slot s.δ ((A.line.suffix a).pick t) i := by
  have live : A.line.pick (a+t)<A.line.bound := Nat.lt_of_le_of_lt v.after v.live
  have mark : A.line.site (A.line.pick (a+t)) := (search _ _ _).yes live
  rw [RankAt,Line.pick_suffix (P:=A.line) e]
  rw [Line.pick_suffix (P:=A.line) e] at live mark
  exact Line.slot_suffix (P:=A.line) e A.metric mark live _

include right left other

theorem read_on_right (v : ReadAt A a t i) : ReadAt B b t i :=
  (read_suffix other).mpr (right.visible ((read_suffix left).mp v))

theorem rank_on_right (v : ReadAt A a t i) : RankAt A a t i = RankAt B b t i := by
  rw [rank_suffix left v,rank_suffix other (read_on_right right left other v)]
  exact right.ordinal (A.line.suffix_measured A.metric _)
    (B.line.suffix_measured B.metric _) ((read_suffix left).mp v)

theorem steps_on_right (v : ReadAt A a t i) (n : Nat) :
    A.line.chart.step (a+i) n + b = B.line.chart.step (b+i) n + a := by
  rw [Line.step_suffix (P:=A.line) left,Line.step_suffix (P:=B.line) other,
    right.orbit ((read_suffix left).mp v)]
  omega

theorem name_on_right {r : Line.Name} (v : ReadAt A a t i)
    (ok : A.line.Names s.δ (a+i) (a+x) r) : B.line.Names s.δ (b+i) (b+x) r :=
  (Line.names_suffix (P:=B.line) other B.metric _ _ _).mpr
    (right.names (A.line.suffix_measured A.metric _) (B.line.suffix_measured B.metric _)
      ((read_suffix left).mp v) ((Line.names_suffix (P:=A.line) left A.metric _ _ _).mp ok))

end Relative

namespace Shield
variable (h : Shield A B a b)

theorem offer_same (θ : Nat) (h : Shield A B a b) :
    A.offer a θ + b = B.offer b θ + a := by
  have e : ∀ c, GSH.Sites.front s c θ = c+(s.δ+400*s.R+θ) :=
    fun c => by unfold GSH.Sites.front; omega
  rw [Timeline.offer,Timeline.offer,e,e,Line.pick_suffix (P:=A.line) h.left,
    Line.pick_suffix (P:=B.line) h.right,h.pick (by omega)]
  omega

variable (pa : A.Tiled P o) (pb : B.Tiled P o') (rel : o'=o+((b:Int)-a))
include h pa pb rel

theorem transfer (θ : Nat) (v : A.line.Visible s.δ (A.offer a θ) (a+i)) :
    B.line.Visible s.δ (B.offer b θ) (b+i) ∧
    A.ordinal a θ (a+i) = B.ordinal b θ (b+i) ∧
    ∀ n, A.line.chart.step (a+i) n + b = B.line.chart.step (b+i) n + a := by
  let d := s.δ+400*s.R+θ
  have e : ∀ c, GSH.Sites.front s c θ = c+d := fun c => by unfold GSH.Sites.front d; omega
  have right := h.right_list pa pb rel (t:=d) (by unfold d;omega)
  unfold Timeline.ordinal Timeline.offer at *
  rw [e] at v
  rw [e,e]
  exact ⟨read_on_right right h.left h.right v,rank_on_right right h.left h.right v,
    steps_on_right right h.left h.right v⟩

end Shield
end
end GSH.Mixed.Geom
