module

public import GSH.Mixed.Translated
public import GSH.Mixed.Dossier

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

theorem cut (δ : Int) (i : Nat) (A : Pay.Tape (Content p M V)) :
    Pay.Tape.cut i (tape δ A)=tape δ (Pay.Tape.cut i A) := by
  funext k
  simp only [Pay.Tape.cut,tape]
  split <;> rfl

theorem lookup (δ : Int) (i : Nat) (A : Pay.Tape (Content p M V)) :
    Pay.Tape.lookup p.L (tape δ A) i=
    (Pay.Tape.lookup p.L A i).map (item δ) := by
  unfold Pay.Tape.lookup tape
  split <;> rfl

theorem mode (δ : Int) (i : Nat) (A : Pay.Tape (Content p M V)) (m : Mode) :
    m.ready p.L i (tape δ A)=m.ready p.L i A := by
  cases m <;> simp [Mode.ready,lookup]

theorem prepare (δ : Int) (A : Pay.Tape (Content p M V)) :
    d.order.prepare p.L (tape δ A)=(d.order.prepare p.L A).map (child δ) := by
  unfold Mandate.order
  cases d.installation with
  | none => rfl
  | some t =>
    cases t with
    | inl z =>
      dsimp only
      split
      · rw [Pay.Order.prepare,Pay.Order.prepare,lookup]
        cases Pay.Tape.lookup p.L A z.age with
        | none => rfl
        | some x =>
          simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,item]
          cases x.target.adjust p.L z.age <;> rfl
      rfl
    | inr k =>
      dsimp only
      rw [Pay.Order.prepare,Pay.Order.prepare]
      split <;> rfl

theorem carry (δ : Int) (A : Pay.Tape (Content p M V))
    (o : Option (Owner (Content p M V))) :
    Dossier.carry (tape δ A) (o.map (child δ))=tape δ (Dossier.carry A o) := by
  cases o with
  | none => exact cut ..
  | some a =>
    cases a with
    | h => rfl
    | v => exact cut ..

theorem reenter (δ : Int) (A : Pay.Tape (Content p M V)) :
    Register.reveal Content.target (Register.capture p.L (tape δ A))=
      tape δ (Register.reveal Content.target (Register.capture p.L A)) := by
  funext k
  simp only [Register.reveal,Register.capture,tape]
  split <;> try rfl
  cases A k with
  | none => rfl
  | some z => exact congrArg some (issued δ z.raw).symm

end Transport
end
end GSH.Mixed.Cold

