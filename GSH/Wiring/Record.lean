module

public import GSH.CountGate.Views
public import GSH.Necklaces.Extras
public import GSH.Dispatch.Shifted

@[expose] public section

/-!
Bridging count and physical tags. Four bounded numerical
fields together with the full angular tag give the record
available to the left after count projection.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto display : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k a b left α Z e num step : Int} {t : S.tag}

structure Record (X : Type) (Z : Int) where
  tag : X
  cycle : Stamp Z
  reach : Stamp (2*Z)
  start : Stamp Z
  mark : Stamp Z

namespace Record
def lead (i : Record X Z) : Int := i.reach.val-Z
def nominal (i : Record X Z) : Int := i.start.val
def phase (i : Record X Z) : Int := i.mark.val
def pitch (i : Record X Z) : Int := i.cycle.val

theorem listed (h : Listed X) (Z : Int) : Listed (Record X Z) := by
  apply Stages.listed_inj (h.prod ((Listed.fin _).prod
    ((Listed.fin _).prod ((Listed.fin _).prod (Listed.fin _)))))
    (fun t => (t.tag,t.cycle,t.reach,t.start,t.mark))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩;simp

theorem encode (t : X) (h : Digit q α) (top : q≤Z)
    (lo : -Z≤x) (hi : x≤Z) (b : 0≤u ∧ u≤Z) :
    ∃ i : Record X Z, i.tag=t ∧ i.pitch=q ∧ i.lead=x ∧ i.nominal=u ∧ i.phase=α := by
  have := h.1;have := h.2
  refine ⟨⟨t,store q (by omega) top,store (x+Z) (by omega) (by omega),
    store u b.1 b.2,store α h.1 (by omega)⟩,rfl,?_⟩
  simp [pitch,lead,nominal,phase,stored]

end Record

structure Harness (C : Equipment S D Q) (π : Plan J H S.tag) where
  lead : H → Int
  nominal : H → Int
  phase : H → Int
  offset : ∀ h, π.offset h=phase h-(lead h+nominal h)
  plain : ∀ t, π.plain t=C.plain t
  exposure : ∀ t, π.exposure t=(C.label t).exposure
  informed : ∀ t, π.informed t=(C.label t).informed
  send : ∀ t x q u α, Digit q α → q≤π.Z → -π.Z≤x → x≤π.Z → 0≤u → u≤π.Z →
    ∃ h, π.tag h=t ∧ π.pitch h=q ∧ lead h=x ∧ nominal h=u ∧ phase h=α

def cable (C : Equipment S D Q) (τ : Tune (Record S.tag Z))
    (vcode : J → Int) (trim : J → Nat) : Plan J (Record S.tag Z) S.tag where
  toTune := τ
  tag := Record.tag
  plain := C.plain
  exposure t := (C.label t).exposure
  informed t := (C.label t).informed
  pitch := Record.pitch
  offset i := i.phase - (i.lead+i.nominal)
  vcode := vcode
  trim := trim

def wire (C : Equipment S D Q) (τ : Tune (Record S.tag Z))
    (bound : τ.Z=Z) (vcode : J → Int) (trim : J → Nat) :
    Harness C (cable C τ vcode trim) where
  lead := Record.lead
  nominal := Record.nominal
  phase := Record.phase
  offset _ := rfl
  plain _ := rfl
  exposure _ := rfl
  informed _ := rfl
  send t x q u α h top lo hi a b := Record.encode t h
    (Int.le_trans top (Int.le_of_eq bound)) (by rw [←bound];exact lo)
    (Int.le_trans hi (Int.le_of_eq bound)) ⟨a,Int.le_trans b (Int.le_of_eq bound)⟩

end
end GSH.Wiring
