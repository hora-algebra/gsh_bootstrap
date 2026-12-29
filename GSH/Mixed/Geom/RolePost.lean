module

public import GSH.Mixed.PartedPost

@[expose] public section

/-! Post contents from the very first visits beyond arbitrary
histories. A port before the history boundary cannot log later
than two delays after the boundary. All later ports begin in
the suffix and end at least L letters into it. -/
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
namespace Late
variable (h : Late F t u x y)
include h


theorem postCopy {o : Cached p M V} (eq : i+y=i'+x) (pos : x+2*s.δ<i)
    (entry : F.readPost t i=some o) :
    F.readPost u i'=some (Transport.post ((y:Int)-x) o) := by
  obtain ⟨_,live,_,a,k,reg,_,e,rfl⟩ := Almanac.post_valid entry
  have pick : (F.line t).pick a.output<(F.line t).bound := e.symm ▸ live
  have after : x<a.output := by have := (k.post h.old pick).2.1;omega
  obtain ⟨c,g,d₀⟩ := h.known k after
  have pay : x+2*s.δ≤a.output := by
    have := h.start k after;have := k.long
    have := F.space.long;omega
  have p : (F.line u).pick c.output=i' := by have := h.pick d₀.output pay;omega
  have w₀ : c.Writes := by unfold PortRef.Writes;rw [←d₀.kind];exact reg
  have bound : (F.line u).pick c.output<(F.line u).bound := by
    have stop : (F.line t).bound+y=(F.line u).bound+x := h.stop
    omega
  rw [←p,d₀.cache]
  exact Almanac.post_exact h.new g w₀ bound

theorem readPost (eq : i+y=i'+x) (pos : x+2*s.δ<i) :
    F.readPost u i'=(F.readPost t i).map (Transport.post ((y:Int)-x)) := by
  cases e : F.readPost t i with
  | some d => exact h.postCopy eq pos e
  | none =>
    cases k : F.readPost u i' with
    | some d =>
      have := h.symm.postCopy eq.symm (by omega) k
      rw [e] at this
      contradiction
    | none => rfl

end Late
end
end GSH.Mixed.Cold

