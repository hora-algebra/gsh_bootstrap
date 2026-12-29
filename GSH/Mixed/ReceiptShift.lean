module

public import GSH.Mixed.Convert

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec GSH.Incidence Hot
open GSH.Pay (Owner Packet Mode Goal)
open scoped Classical
noncomputable section
namespace Transport
variable {M V : Type} {p : Param} {U : Beacon.Tables p} {δ x y : Int}
    {i j k m n : Nat} {d : Mandate p M V}
    {A B : Pay.Tape (Content p M V)}
    {e : Owner (Content p M V)} {u : Start p M V}

theorem propose (a : EqAt U δ x y) (d : Mandate p M V) (o : Owner (Content p M V)) :
    d.propose y (child δ o)=d.propose x o := by
  cases o with
  | h e => obtain ⟨_,r⟩ := e;cases r <;> rfl
  | v e q g =>
    obtain ⟨t,r⟩ := e
    simp only [child,item,Mandate.propose]
    rcases h : d.installation with _|(_|_)
    · rfl
    · rcases r with ⟨s,f⟩|r
      · simp only [entry,post,shift_eq a]
      rfl
    rfl

theorem allowed (a : EqAt U δ x y) (d : Mandate p M V) (o : Owner (Content p M V)) :
    d.allowed y (child δ o) ↔ d.allowed x o := by
  simp only [Mandate.allowed,propose a]

theorem install (a : EqAt U δ x y) (d : Mandate p M V) (A : Pay.Tape (Content p M V)) :
    (d.command y).install p.L (tape δ A)=
      ((d.command x).install p.L A).map (child δ) := by
  simp only [Pay.Receipt.install,Mandate.command,prepare]
  by_cases permit : d.mode.permit d.order=true
  · simp only [permit,ite_true]
    cases d.order.prepare p.L A with
    | none => rfl
    | some o =>
      simp only [Option.map_some,Mandate.admit,allowed a]
      by_cases accepts : d.allowed x o <;> simp [accepts]
  · simp only [permit,Bool.false_eq_true,ite_false,Option.map_none]

theorem next (a : EqAt U δ x y) (d : Mandate p M V) (o : Option (Owner (Content p M V))) :
    d.next y (o.map (child δ))=d.next x o := by
  cases o with
  | none => rfl
  | some o =>
    simp only [Mandate.next,Option.map_some,Option.bind_some,propose a]

end Transport
end
end GSH.Mixed.Cold

