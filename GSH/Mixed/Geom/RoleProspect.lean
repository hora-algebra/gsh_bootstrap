module

public import GSH.Mixed.Geom.RolePost

@[expose] public section

/-! The packet logged at every compulsory site strictly beyond
the hypothetical post is independent of the past. -/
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

open Hot
namespace LowParallel
variable (h : LowParallel F l r w k)
include h


theorem after_prospect (after : prospect s k w < i)
    (yes : (F.line (l++w)).post (headAt l+i)) : L≤i := by
  let A := F.actual (l++w) h.old
  change A.line.post (headAt l+i) at yes
  rw [A.post] at yes
  obtain ⟨c,use,e⟩ := yes
  obtain ⟨z,q,j,y,v,out,right,_,rfl⟩ :=
    Tape.compulsory.exact use A.syntax_ok A.space
  have active := (Kind.sides q).mpr (Or.inr right)
  change Finished (l++w) z q j y v at out
  rcases out.split with ⟨u,old,rfl⟩|future
  · have := inherited old active h.capL w s;omega
  have := future.active_after h.tail active
  unfold GSH.Sites.place locate at *
  unfold headAt width at *
  omega

theorem readPost (after : prospect s k w < i) :
    F.readPost (r++w) (headAt r+i)=(F.readPost (l++w) (headAt l+i)).map
      (Transport.post ((headAt r:Int)-headAt l)) := by
  by_cases late : L≤i
  · exact h.late.readPost (by omega) (by have := F.space.facts;omega)
  cases e : F.readPost (l++w) (headAt l+i) with
  | some a => exact (late (h.after_prospect after (Almanac.post_valid e).2.2.1)).elim
  | none =>
    cases f : F.readPost (r++w) (headAt r+i) with
    | some a => exact (late (h.symm.after_prospect after (Almanac.post_valid f).2.2.1)).elim
    | none => rfl

end LowParallel
end
end GSH.Mixed.Cold

