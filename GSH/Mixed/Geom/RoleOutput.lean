module

public import GSH.Mixed.Geom.RoleRead

@[expose] public section

/-! Each still-unseen output, including the central one when
applicable, has the same closing packet, address and core
identifiers. Its left pilot address agrees modulo the signed
comparison order. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


open GSH.Bidding


theorem MiddleShift.of_moved (k : Moved ((y:Int)-x) a a') :
    MiddleShift a a' x y := by
  have := k.output
  refine ⟨k.kind.symm,?_,?_,by omega,?_⟩
  · unfold PortRef.CoreEq
    rw [k.saved]
  · rw [k.left];exact EqAt.move ..
  apply Fin.ext
  have hm := k.right
  unfold PortRef.right at hm
  omega

namespace RoleSeam
variable (h : RoleSeam L t u x y i j)
include h

theorem symm : RoleSeam L u t y x j i := by
  rcases h with ⟨e,k,f⟩|⟨_,_,hit⟩
  · exact .inl ⟨e.symm,f,k⟩
  exact .inr ⟨_,_,hit.symm⟩

theorem known (old : c.Known L t) (after : i≤c.output) :
    ∃ c', c'.Known L u ∧ MiddleShift c c' x y ∧ j≤c'.output := by
  rcases h with ⟨e,_⟩|⟨a,a',hit⟩
  · obtain ⟨c',see,late⟩ := e.map old after
    exact ⟨c',see.seen',MiddleShift.of_moved see.moved,late⟩
  rcases hit.starts old after with rfl|⟨c',yes,move,late⟩
  · exact ⟨a',hit.new.known,hit.shift,Nat.le_of_lt hit.new.later⟩
  exact ⟨c',yes,MiddleShift.of_moved move.moved,
    Nat.le_of_lt (Nat.lt_trans hit.new.later late)⟩

theorem subsequent (old : c.Known L t) (after : i≤c.output)
    (next : z.Known L t) (later : c.output<z.output) :
    ∃ z', z'.Known L u ∧ z.Shift z' x y ∧ j≤z'.output := by
  rcases h with ⟨e,_⟩|⟨a,a',hit⟩
  · exact e.later old after next later
  obtain ⟨z',yes,move,late⟩ := hit.tail.all next
    (Nat.lt_of_le_of_lt (hit.old.first _ old after) later) hit.shift.output
  exact ⟨z',yes,move,Nat.le_of_lt (Nat.lt_trans hit.new.later late)⟩

end RoleSeam
end
end GSH.Mixed.Cold

