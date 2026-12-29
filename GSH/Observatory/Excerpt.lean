module

public import GSH.Observatory.Docket

@[expose] public section

/-!
The tape alphabet and the type of the closing-data map
are both chosen before the reporting level is supplied.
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

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

abbrev Material (s : GSH.Sites.Scale) (S : Station K G) (Aux : Type) :=
  Intervals.Table s S × Aux

abbrev Excerpt (_k : First e) (s : GSH.Sites.Scale) (b : Nat) (Aux : Type) :=
  Incidence.Record D M V b (Material s S Aux)

namespace Excerpt
theorem listed (k : First e) (s : GSH.Sites.Scale) (b : Nat)
    (v : Listed V) (a₀ : Listed Aux) : Listed (Excerpt k s b Aux) :=
  Incidence.Record.listed D b ⟨_,K.mem⟩ v
    ((Intervals.tables (s:=s) (S:=S) (E₀:=e.early)).prod a₀)

variable (s : GSH.Sites.Scale) (N : r.System Y c)

def exposed (q m : Int) : Intervals.Table s S :=
  if h : 0<q ∧ q≤r.plan.d then Intervals.put s (r.circuit N) ⟨q,h.1,h.2⟩ m
  else fun _ => quietDocket S

theorem valid (ρ : Pitch r.plan) (m : Int) :
    exposed s N ρ.q m=Intervals.put s (r.circuit N) ρ m := by
  rw [exposed,dite_eq_left ⟨ρ.pos,ρ.size⟩]

variable (f : Defaults D M V) (b : Nat)

def read (q m : Int) (t : Aux) : Excerpt k s b Aux :=
  (Reading.direct N m).payload b q f (exposed s N q m,t)

def table (x : Excerpt k s b Aux) : Intervals.Table s S := x.extra.1
def more (x : Excerpt k s b Aux) : Aux := x.extra.2


variable {s N b}

theorem tab (q m : Int) (t : Aux) :
    (read s N f b q m t).extra.1=exposed s N q m := (Eq.refl _).symm

theorem auxiliary (q m : Int) (t : Aux) :
    (read s N f b q m t).extra.2=t := (Eq.refl _).symm

def labels (s : GSH.Sites.Scale) (N : r.System Y c) (f : Defaults D M V) (b : Nat)
    {g : RawScale} (R : Raw A g) (other : Geom.Run A → Geom.Prior → Aux) :
    Geom.Run A → Geom.Prior → Excerpt k s b Aux :=
  fun F p => read s N f b F.q (F.count R) (other F p)

theorem saved {g : RawScale} (R : Raw A g)
    (other : Geom.Run A → Geom.Prior → Aux) :
    Intervals.Saved (s:=s) (r.circuit N) R (labels s N f b R other)
      (fun x => x.extra.1) := by
  intro F p j eq
  change exposed s N F.q (F.count R)=_
  rw [eq,valid]

end Excerpt
end
end GSH.Fixture

