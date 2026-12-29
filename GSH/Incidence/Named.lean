module

public import GSH.Incidence.Inspection

@[expose] public section

/-!
A local test can use names of possible starts without reading
an unbounded gap as a finite value. Evaluate the names only at
the projection to the ordered timeline.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open High Pulse
variable {J C : Type} {k : Nat} (g : H → Option J)

def readdress (x : Directed C V H) : Directed C V J := (x.1,x.2.bind g)

def renameProbe (b : Pulse.Extra C V H M n) : Pulse.Extra C V J M n :=
  b.map fun a => (a.1,readdress g a.2)

def renameSignal (x : Local C V H M n) : Local C V J M n :=
  ⟨x.cmd,x.start.bind g,x.data,x.b⟩

theorem remap_extra (b : Pulse.Extra C V H M n) (x : High.Vector M n) (y : Flags n) :
    Pulse.extra (renameProbe g b) x y = (Pulse.extra b x y).map (readdress g) := by
  rcases b with _|⟨q,r⟩
  · rfl
  simp only [Pulse.extra,renameProbe,Option.map_some,ask]
  split <;> rfl

theorem remap_local (B : Table T C n) (a : Rule C V H M n) (b : Rule C V J M n)
    (h : ∀ x y, b x y=(a x y).map (readdress g)) (x : High.Vector M n) (y : Flags n) :
    issue B b x y=renameSignal g (issue B a x y) := by
  rw [issue,issue,h]
  rcases a x y with _|⟨q,r⟩ <;> rfl

def renameAnswer (v : Reading p V H M k) : Reading p V J M k :=
  ⟨renameSignal g v.signal,v.tail⟩

def Steady.redirect (v : Steady p M V H) : Steady p M V J :=
  ⟨v.command,v.start.bind g,v.amount⟩

theorem remap_settle (K : Service T p) (v : Reading p V H M K.n) (r : M) :
    settle K (renameAnswer g v) r=(settle K v r).redirect g := by
  have h : force K (renameAnswer g v) ↔ force K v := by
    simp [force,Sends,renameAnswer,renameSignal]
  simp only [settle,h]
  rfl
end
end GSH.Dispatch
