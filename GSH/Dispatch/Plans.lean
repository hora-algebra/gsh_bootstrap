module

public import GSH.Beacon.Sender
public import GSH.Pulse.Priority
public import GSH.Mixed.PacketNames
public import GSH.Mixed.Target

@[expose] public section

/-!
Acyclic choice of the high command, comparison and pilot alphabets.
The address at which an exceptional high calculation is started
can be unbounded and does not occur in the command alphabet.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Mix.Residues

abbrev In (p : Param) (V : Type) := Color p × V
abbrev Out (p : Param) (M V : Type) := Response p M V × Bool
abbrev Call (p : Param) (M V : Type) := Proposal p M V × Bool
abbrev Service (T : Avoider.Action A M V) (p : Param) := Pulse.Kit T (Call p M V)

def pair (i : In p V) (o : Out p M V) : Call p M V := (⟨i.1,i.2,o.1⟩,o.2)
def first (c : Call p M V) : In p V := (c.1.x,c.1.claim)
def last (c : Call p M V) : Out p M V := (c.1.data,c.2)

theorem combine (c : Call p M V) : pair (first c) (last c)=c := rfl

def request (i : In p V) (o : Out p M V) : Pulse.Offer (Call p M V) V :=
  ⟨pair i o,i.2,o.1.y⟩

def cross (x y : Call p M V) (point : Option H) : Pulse.Directed (Call p M V) V H :=
  (request (first x) (last y),point)

def emptyHistory (p : Param) : Replacement p :=
  ⟨fun _ => none,none,none,fun _ => none⟩

def initial (p : Param) (T : Avoider.Action A M V) : Call p M V :=
  let c : Color p := ⟨0,by omega⟩
  let o : PacketSpec.Recall p M V :=
    ⟨⟨0,by have := p.L.age; have := p.L.window; omega⟩,false,fun _ => T.zero⟩
  (⟨c,T.zero,⟨Beacon.Tables.noColor p,c,T.zero,fun _ => HName.default p,emptyHistory p,o⟩⟩,false)

theorem listed (p : Param) (hm : Listed M) (hv : Listed V) :
    Listed (Call p M V) := (proposal p hm hv).prod bools

structure Basis {A M V : Type} (T : Avoider.Action A M V) where
  p : Param
  U : Beacon.Tables p
  D : Beacon.Ports U (Beacon.Ports.required p)
  K : Service T p
  separate : Coprime (2*K.τ) D.order

theorem basis (ha : Listed A) (hm : Listed M) (hv : Listed V)
    (T : Avoider.Action A M V) (law : Laws T) (B : Nat) (pos : 0<B)
    (L : Pay.Limits) (hist : Nat) :
    ∃ w : Basis T, w.p.L=L ∧ w.p.hist=hist ∧ w.p.B=B := by
  obtain ⟨letters,enum⟩ := ha
  obtain ⟨values,mem⟩ := hm
  have pm := Mix.Phases.prod_pos values.length
  obtain ⟨p,U,ll,hh,bb,cop⟩ := Beacon.tables B pos L hist _ (Int.mul_pos (by decide : (0:Int)<2) pm)
  obtain ⟨D,hD⟩ := Beacon.Ports.make U (Beacon.Ports.required p) (by omega) cop
  have hM : Listed M := ⟨_,mem⟩
  obtain ⟨xs,all⟩ := hM.prod High.listBool
  obtain ⟨n,large,R,ready⟩ := Pulse.choose hM hv (listed p hM hv)
    (initial p T) T law.onto (Pulse.budget xs.length)
  exact ⟨⟨p,U,D,⟨letters,values,xs,enum,mem,all,n,large,R,ready⟩,hD⟩,ll,hh,bb⟩

end
end GSH.Dispatch
