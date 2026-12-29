module

public import GSH.Necklaces.Small
public import GSH.Setup.Header

@[expose] public section

/-!
Deployment through the actual two-level station. The direct
output contains only the right part of the call. Its alphabet
is specified before any choice of the reporting rows.
-/
set_option autoImplicit false
namespace GSH.Necklaces
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch GuardBook GuardScale
variable {A M V P R I J H E : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {h : Nat} {B : Before K D J h}


structure Budget where
  pad : Int
  tolerance : Int
  table : Nat
  losses : Nat

def extended (w : Schema I P R) (n : Nat) (out : J → R) :
    Pinning.Policy n J (Params I P × Option P) w.C where
  order := fun j => (w.block j).size
  positive := fun j => (w.block j).sp
  ordinary := fun j q o b => w.protect j (later (out o) b.1 q) (fun _ => True)
  inner := fun j t o b k => w.protect j (first (out o) b.1 t) (Pins k)
  rich := fun j _ _ _ => w.every j _
  complete := fun j o b _ h => w.uniform j (out o) b.1 h
  dummy := Summary.zero w.toScale

def deploy (B : Before K D J h) (w : Schema I P R) (out : J → R)
    (a : Budget) : After B where
  B := Params I P × Option P
  C := w.C
  guards := extended w K.n out
  param := w.params.prod w.phases.opt
  aux := w.aux
  pad := a.pad
  tolerance := a.tolerance
  table := a.table
  losses := a.losses+82

def bind (B : Before K D J h) (w : Schema I P R) (out : J → R)
    (a : Budget) : Binding (deploy B w out a).config w where
  params := Prod.fst
  right := out
  record := id
  order := fun _ => rfl
  laterL := by rintro _ _ _ _ _ ⟨l,x,_,v⟩;exact ⟨l,x,v⟩
  laterR := by rintro _ _ _ _ _ ⟨l,x,v⟩;exact ⟨l,x,v⟩
  firstL := by rintro _ _ _ _ _ _ ⟨l,x,k,v⟩;exact ⟨l,x,k,v⟩
  firstR := by rintro _ _ _ _ _ _ ⟨l,x,v⟩;exact ⟨l,x,v⟩

abbrev Data (B : Header.Ready K D) :=
  Schema (Name B.cutoff A) (Stamp B.cutoff) (Out p M V)

def library (B : Header.Ready K D) (hv : Listed V) (r : Int) : Data B :=
  ⟨⟨max r 1000,by omega⟩,letters ⟨_,K.enum⟩ _,Listed.fin _,
    (response p ⟨_,K.mem⟩ hv).prod PacketSpec.bools⟩

def project (x : Header D M V) := Dispatch.last x.call

def guarded (B : Header.Ready K D) (w : Data B) (a : Budget) :=
  deploy B w project a

def binding (B : Header.Ready K D) (w : Data B) (a : Budget) :
    Binding (guarded B w a).config w := bind B w project a

theorem copies (B : Header.Ready K D) (w : Data B) (a : Budget) :
    82+reserve n B.lamp.k<(guarded B w a).config.copies ∧
    a.losses+reserve n B.lamp.k<(guarded B w a).config.copies := by
  have q := (guarded B w a).room.1
  change a.losses+82+reserve n B.lamp.k<_ at q
  omega

end
end GSH.Necklaces

