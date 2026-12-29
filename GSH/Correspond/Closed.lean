module

public import GSH.Correspond.Shifted

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

theorem fraction (pos : 0<q) (env : -Z≤x ∧ x≤Z) :
    -Z≤x/q ∧ x/q≤Z := by
  have h := Int.mul_le_mul_of_nonpos_left (show -Z≤0 by omega) (show 1≤q by omega)
  have k := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤Z+1 by omega)
  rw [Int.mul_one] at h k
  exact ⟨(Int.le_ediv_iff_mul_le pos).mpr (by omega),
    by have := (Int.ediv_lt_iff_lt_mul pos (a:=x) (b:=Z+1)).mpr (by omega);omega⟩

theorem normalize (line : o₀.represent N j w)
    (signal : N.trigger ((o₀.span-W.reach)/o₀.q) t)
    (cut : w-W.reach=j.q*m+v+d*(j.q*N.s.period))
    (near : -π.Z≤v ∧ v≤π.Z) :
    ∃ n, N.trigger n t ∧ -π.Z≤n-m ∧ n-m≤π.Z := by
  have actual := line.test.mp signal
  have h := fraction j.pos near
  refine ⟨v/j.q+m,?_,by omega⟩
  apply (repeated _).mp actual
  rw [cut,Int.mul_left_comm d j.q,
    show j.q*m+v+j.q*(d*N.s.period)=v+j.q*(m+d*N.s.period) by rw [Int.mul_add];omega,
    Int.add_mul_ediv_left _ _ (Int.ne_of_gt j.pos),←Int.add_assoc,Int.add_mul_emod_self_right]


namespace Confirm
variable {W} (b : W.Confirm C₁ o₀ j g x left r c₀ v e y α m tail pad drop i h h' a₁ w₁)
include b

theorem count :
    r-(x+(v+y))-W.reach=
      j.q*(a₁.face.age N.s+w₁.face.age N.s)+(tail-(x-left+(v+y))-W.reach)+
        (pad+drop)*(j.q*N.s.period) := by
  have q : m=a₁.face.age N.s+w₁.face.age N.s+pad*N.s.period := b.joins.count
  have e := b.counts
  rw [q,Int.mul_add j.q,Int.mul_left_comm j.q pad] at e
  rw [Int.add_mul pad]
  omega

theorem prohibited (armed : N.trigger ((o₀.span-W.reach)/o₀.q) t)
    (later : Ahead W.reg W.step r c₀ k e t u (some i))
    (small : j.q≤L.Q)
    (near : -π.Z≤tail-(x-left+(v+y))-W.reach) (pos : 0≤W.reach) : False := by
  have hi := b.near.2
  have v₀ := b.target.veto
  rw [decide_eq_true small] at v₀
  obtain ⟨d,g,a,l⟩ := W.normalize b.time armed b.count ⟨near,by omega⟩
  exact later.conflict v₀ b.source.actual.valid b.source.actual.high
    (congrArg some b.source.tag.symm) g (by omega)

end Confirm
end Circuit
end
end GSH.Terminal
