module

public import GSH.Mixed.Geom.LedgerReady

@[expose] public section

/-! Simultaneous realization of the ledger and thinning bounds.
The orders named single, opposite and binary are left entirely free
for the subsequent construction of angular tables. -/
set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Cold GSH.Mixed.Cold.Dossier

namespace LedgerBounds

def schedule (Θ : Nat) : GSH.Control.Scales where
  lag := 1
  c := 2*Θ+401
  a := 2*Θ+421
  K := 1000*(1+(2*Θ+421)+(2*Θ+401)+20)
  lag_pos := Nat.zero_lt_one
  slack := Nat.le_refl _
  overlap := by omega

def archive (h : Nat) := Bidding.horizon h+22
def clearance (h : Nat) := archive h+12000

def retreat (h : Nat) :=
  let Θ := clearance h
  5*(schedule Θ).K+2*Θ+3+(h+(23+2*Bidding.horizon h))

def lifetimeAt (h : Nat) :=
  100*(2*stride h+(Bidding.horizon h+250)+100000+h+(33+h)+retreat h+2)

def limits (h : Nat) : GSH.Pay.Limits where
  R := Bidding.horizon h+250
  d := lifetimeAt h
  k := retreat h
  H := 100*(archive h+lifetimeAt h+10000)
  age := by omega
  window := by unfold lifetimeAt;omega
  reserve := by unfold retreat;dsimp;omega
  veryLong := by omega

theorem reserveAt (h : Nat) : clearance h+(h+(23+2*Bidding.horizon h))≤retreat h := by
  unfold retreat;dsimp;omega

theorem thinning (h : Nat) {p : Param} (size : p.L=limits h) :
    Bounds p (schedule (clearance h)) (clearance h) 1 := by
  refine ⟨Nat.le_refl _,?_⟩
  rw [size]
  change 5*(schedule (clearance h)).K+2*clearance h+1+1<retreat h
  unfold retreat;dsimp;omega

def uniform (h : Nat) := 100*archive h*100000000000

def free (h : Nat) : Param :=
  ⟨limits h,1,archive h,1,1,1,Nat.zero_lt_one,by decide⟩

def requested (h : Nat) (p : Param) :=
  PortPack.reserve p (PortPack.budget p (h+3) (Bidding.horizon h)) 100000000000

def cards (h : Nat) := uniform h+requested h (free h)+1

theorem invariant (h : Nat) {p : Param} (size : p.L=limits h) :
    requested h p=requested h (free h) := by
  unfold requested PortPack.reserve PortPack.budget capacity
  rw [size]
  rfl

theorem build {h : Nat} (large : 10^6≤h) (p : Param) (size : p.L=limits h)
    (hist : p.hist=archive h) (tall : p.B=cards h) :
    LedgerBounds p h (clearance h) := by
  refine ⟨large,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hist];exact Nat.le_refl _
  · rw [size];exact Nat.le_refl _
  · rw [hist];exact Nat.le_refl _
  · rw [size];exact reserveAt h
  · rw [size];exact Nat.le_refl _
  · rw [hist,size];exact Nat.le_refl _
  · rw [hist,tall]
    change uniform h≤cards h
    unfold cards;omega
  · change requested h p≤p.B
    rw [invariant h size,tall]
    unfold cards;omega

end LedgerBounds
end GSH.Fixture
