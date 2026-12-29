module

public import GSH.Dispatch.Unshifted

@[expose] public section

/-!
Criterion I in §15.1. On the additional interval starting
before the cutoff of the first long answer the cap test only
needs one small phase. Include the case of no long answer.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}
open Pilot
variable {role : Physical.Role K.n} {Q : S.tag → Int → Int → Prop}
    {mode : Mode S.B role m} {α v w y' iso : Int}
    {extraDraft : S.B.Draft z role j a₁ o}
    {batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α}
    {s : Fin n} {idx : Fin P.copies}

theorem inner (shape : S.Shape (shift f x) z family)
    (ready : ∀ i, i<K.n → q<(S.F.lev (i+1)).d)
    (pos : 0<q) (starts : family.late=true → l≤x+(S.F.lev (family.h.val+1)).W)
    (ends : (S.F.lev K.n).M+K.τ*q≤r-x) :
    S.cert f x z q l r (q*K.τ) := by
  left
  cases e : family.late with
  | false =>
    exact ⟨K.n,⟨Nat.le_refl _,shape.all e,by intros;omega,by intros;omega,
      ends,pos,fun i _ h => ready _ h⟩,rfl⟩
  | true =>
    exact ⟨family.h.val,⟨Nat.le_of_lt family.h.isLt,shape.previous,fun _ => shape.large e,
      fun _ => by have := starts e;omega,ends,pos,fun i _ h => ready _ h⟩,rfl⟩

theorem small_room
    (early : L.Q≤P.pad) (small : q≤L.Q) (pos : 0<q) :
    (∀ i, i<K.n → q<(S.F.lev (i+1)).d) ∧ K.τ*q≤S.width ∧ L.k+12*L.b≤S.width := by
  have high (i : Nat) : L.Q<(S.F.lev (i+1)).d := by
    have v : 10000*P.pad<(S.F.lev (i+1)).d := S.B.period_bound i
    have := P.pp
    omega
  refine ⟨fun i _ => by have := high i;omega,?_⟩
  have kp := K.large
  obtain ⟨i,e⟩ : ∃ i, K.n=i+1 := ⟨K.n-1,by omega⟩
  have h := S.F.strong (i:=i) (by omega)
  rcases h with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have h := high i
  have := L.look
  have := S.F.ap
  have := Int.mul_le_mul_of_nonneg_left (show q≤(S.F.lev (i+1)).d by omega) (Int.le_of_lt P.tp)
  unfold width
  have eq : S.F.lev K.n=S.F.lev (i+1) := congrArg S.F.lev e
  rw [eq]
  omega

def farEnd (L : Orbit.Lamp A) (d x r : Int) :=
  x+31*S.F.N+3*d+L.k≤r

theorem smallStretch (room : S.Room L f x d δ)
    (early : L.Q≤P.pad) (small : q≤L.Q)
    (per : Mix.Period.Least q g) (same : Mix.Period.Same l r f g)
    (onset : l≤x+500*S.width) (late : S.farEnd L d x r) :
    Orbit.Stretch L f g q d l r ∧ S.Outer L q d x l r ∧
      (S.F.lev K.n).M+K.τ*q≤r-x ∧ 3*(L.k+q)≤δ ∧ d≤Clock.trigger δ := by
  obtain ⟨_,warm,look⟩ := S.small_room early small per.1
  have := L.bp
  have := L.kp
  have := per.1
  have := Int.mul_le_mul_of_nonneg_right (show 1≤K.τ by have := P.tp;omega) (Int.le_of_lt per.1)
  rw [Int.one_mul] at this
  have := S.width_bounds
  have := room.fit
  have := room.wide
  have he := S.F.ap
  unfold farEnd at late
  have m : (S.F.lev K.n).M≤S.width := by unfold width;omega
  refine ⟨⟨per,by omega,same,fun _ => ?_⟩,
    ⟨per.1,by omega,warm,look,by omega,late⟩,by omega,by omega,by unfold Clock.trigger;omega⟩
  exact ⟨x+S.F.N,by omega,by omega,room.marks _ ⟨by omega,by omega⟩⟩

end Station
end
end GSH.Dispatch
