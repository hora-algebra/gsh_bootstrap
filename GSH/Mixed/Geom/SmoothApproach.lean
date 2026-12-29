module

public import GSH.Mixed.Geom.SmoothOwners

@[expose] public section

/-! All directed observations through previously resolved port
packets. At a radial read the literal letters suffice. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace SmoothSite
variable {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    (e : SmoothSite F r w v q)
include e

theorem arrival (k : F.RegularArrival w j) (y : j≤q) : F.RegularArrival v j := by
  refine ⟨(e.same_visit y).mp k.1,?_⟩
  rcases k.2 with a|⟨i,t,p,n⟩
  · exact .inl (((e.raw.pick 0).eq (by omega)).symm.trans a)
  exact .inr ⟨_,t,(e.same_visit (Nat.le_trans (Nat.le_of_lt t) y)).mp p,
    ((e.raw.next (i:=i) (.inl rfl)).eq (by omega)).symm.trans n⟩

theorem prev (k : F.Prev w i j) (y : i≤q) : F.Prev v i j := by
  have j0 := Nat.le_trans (Nat.le_of_lt k.1) y
  exact ⟨k.1,e.arrival k.2.1 j0,by rw [←e.same_block y,←e.same_block j0];exact k.2.2⟩

theorem prior (k : F.Prior h w i j) (y : i≤q) : F.Prior h v i j := by
  have j0 := Nat.le_trans (Nat.le_of_lt k.1) y
  exact ⟨k.1,(e.same_visit j0).mp k.2.1,by rw [←e.same_block y,←e.same_block j0];exact k.2.2⟩

theorem west {x : Int} {u : D.W.Raw}
    (k : F.UsesWest h x u w i) (y : i≤q) : F.UsesWest h x u v i :=
  fun j m => k j (e.symm.prior m y)

theorem opened (k : F.OpenOK h w a) (y : a.output≤q) : F.OpenOK h v a := by
  refine ⟨e.second,?_⟩
  have g := k.2
  cases t : a.west with
  | some j =>
    rw [t] at g
    exact e.west g y
  | none =>
    rw [t] at g
    obtain ⟨z,l,⟨p,b,m⟩,c⟩ := g
    exact ⟨z,l,⟨p,e.prev b y,m⟩,e.west c y⟩


theorem later_visit (k : F.Later h w i j)
    (enough : block (F.changed w) i+h<block (F.changed w) q) :
    F.Later h v i j ∧ j<q := by
  have y := k.2.2
  have m := is_after (w:=w) (F:=F) (i:=j) (q:=q) (by omega)
  have i0 := Nat.le_of_lt (Nat.lt_trans k.1 m)
  exact ⟨⟨k.1,(e.same_visit (Nat.le_of_lt m)).mp k.2.1,by
    rw [←e.same_block i0,←e.same_block (Nat.le_of_lt m)];exact y⟩,m⟩

omit e in
theorem next_visit (k : Attend (F.changed w) j)
    (early : block (F.changed w) j<block (F.changed w) q) :
    (F.changed w).next j≤q := by
  obtain ⟨live,n,eq⟩ := k
  unfold block at early
  rw [(F.changed w).visit eq live] at early
  have lo := ((F.changed w).lt_label.mp early).1
  rw [Chart.step_succ,eq] at lo
  exact lo

theorem covered (k : F.Ambient h w i z)
    (enough : block (F.changed w) i+h<block (F.changed w) q) : F.Ambient h v i z := by
  obtain ⟨j,v1,y,lo,hi⟩ := k
  have l := next_visit v1.2.1 (Nat.lt_of_le_of_lt v1.2.2 enough)
  have c := Nat.le_trans hi l
  refine ⟨_,(e.later_visit v1 enough).1,⟨Nat.lt_of_le_of_lt c e.later,
    (e.now.same z c).symm.trans y.2⟩,lo,?_⟩
  rw [←(e.now.next (i:=j) (.inl rfl)).eq l]
  exact hi

theorem forecast {x : Int} {u : D.E.Raw} (k : F.UsesEast h x u w i)
    (enough : block (F.changed w) i+h<block (F.changed w) q) : F.UsesEast h x u v i := by
  have y := is_after (w:=w) (F:=F) (i:=i) (q:=q) (by omega)
  rw [e.same_block (Nat.le_of_lt y),e.same_block (Nat.le_refl _)] at enough
  exact fun z r => k _ (e.symm.covered r enough)

theorem morning {l : D.E.Mark} {d : Int}
    (k : F.LabelEast (B:=B) Z d l w i)
    (enough : block (F.changed w) i+10<block (F.changed w) q) :
    F.LabelEast (B:=B) Z d l v i := by
  obtain ⟨j,v1,x,a,y,m,b,c,t⟩ := k
  obtain ⟨z,j0⟩ := e.later_visit v1 enough
  refine ⟨_,z,x,a,y,m,?sends,c,t⟩


  refine Mix.Terminal.actual_next B.future b (r:=q) ?_ (by omega)
  intro i lo hi
  have lit := e.same.literal (i:=i.toNat) (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0≤i),eq_comm] at lit

end SmoothSite
end
end GSH.Mixed.Cold

