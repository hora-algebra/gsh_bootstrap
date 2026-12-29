module

public import GSH.Fixture.Bottom

@[expose] public section

/-!
Low primaries for the actual incidence records. Only the
residue and commanded output offset are appended to the right
name. Their ranges are fixed at the bottom stage.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

namespace First
variable (k : First e)

abbrev Opening (_k : First e) := Incidence.Opening D V
abbrev offsets (_k : First e) := Fin (3*e.early.d.toNat+1)
abbrev ticks (k : First e) := Fin k.bottom.T.toNat
abbrev Closing := Incidence.Closing D M V × k.offsets × k.ticks × k.post

theorem openings (v : Listed V) : Listed k.Opening := Incidence.Opening.listed _ v

theorem closings (v : Listed V) : Listed k.Closing :=
  (Incidence.Closing.listed D ⟨_,K.mem⟩ v).prod ((Listed.fin _).prod ((Listed.fin _).prod (Listed.fin _)))

def vcode (b : k.Closing) : Int := b.2.2.1.val
def trim (b : k.Closing) : Nat := b.2.1.val

def closer (name : Incidence.Closing D M V) (post : k.post) (j : k.offsets) (i : Int) : k.Closing :=
  (name,j,⟨(i%k.bottom.T).toNat,by
    have := Int.emod_lt_of_pos i k.bottom.tp
    have := k.bottom.tp
    omega⟩,post)

theorem correct (name : Incidence.Closing D M V) (post : k.post) (j : k.offsets) (i : Int) :
    k.vcode (k.closer name post j i)=i%k.bottom.T :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (Int.ne_of_gt k.bottom.tp))

end First

namespace Level
variable (r : Level k)

def tune : CountClock.Tune k.Label :=
  ⟨e.B,k.Y,k.Z,e.early.d,k.bottom,r.W,r.positive,r.factor,r.height,r.high,r.divisible⟩

abbrev plan (r : Level k) := Wiring.cable C r.tune k.vcode k.trim

def wiring : Wiring.Harness C r.plan := Wiring.wire C r.tune rfl k.vcode k.trim

abbrev System (r : Level k) (extra : Type) (c : Nat) :=
  CountClock.Machine r.plan k.Opening extra c

theorem compile {extra : Type} (v : Listed V) (data : Listed extra) (c : Nat) :
    Nonempty (r.System extra c) :=
  CountClock.build r.plan (k.openings v) (k.closings v) k.listed data c

end Level
end
end GSH.Fixture

