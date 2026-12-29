module

public import GSH.Inscription.Position

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles

open High Mix.Period
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X} {h₀ : S.tag}
    {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}
    {seat : Seated W F₀ B} {a' b' i' j' : Nat}
open Assimilation

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}


set_option maxHeartbeats 1200000 in
theorem issueAt (fee : Allowance B W s costs slack)
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
    (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j))
    (D₀ : Dispatch.Clock D lamp₀) (tune : Pilot.Tune P lamp₀)
    (common : Pilot.Common lamp₀ π.d K.τ B.num)
    (C₁ : Wiring.Harness C₀ π) (anchors : Dispatch.Lists p)
    (input output : V) (action : HAction p M V)
    (size : Stage F₀ B W)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ : Inscription.Labels C₀ (X × a₀.Point)) (ξ : X) (assign : S.tag → Int → Int → Z) :
    Nonempty (Issued seat C₁ table₀ ν μ ξ assign w o₀ window origin t₀ p₀ path costs slack j q post anchors input output action D₀) := by
  obtain ⟨turn,target,_,old⟩ := fee.near sel (p₀:=p₀) D₀ anchors
    (fun _ => False) input output action
  obtain ⟨job,angle,res,bearing⟩ := uniform sel fee.cap D₀ anchors
    (fun _ => False) input output action old.place
  have high := res.high lane seat.fits ⟨Nat.le_refl _,Nat.le_add_right ..⟩
  have room := seat.room fee.localFit lane
  have digit := seat.fits.digit t₀ (path.time j)
  have clear := unobstructed lane seat.fits table₀ ν
  let sample := Rejoin.packet F₀ B t₀ (path.time j)
  let grid := F₀.grid t₀
  obtain ⟨family,⟨seats⟩⟩ := B.ordinaryAtSupply μ (ξ,angle) fee.localFit.budget fee.localFit.halo
    digit clear D₀ tune room job (plainAt T R t₀) grid sample
  by_cases fail : ∃ a, ¬B.Open (line R.letter (letters t₀)) (plainAt T R t₀)
      (aliveAt t₀) (seats.spot a)
  · obtain ⟨a,stopped⟩ := fail
    obtain ⟨tag,v,veto,_,real,_⟩ := seats.taken a
    obtain ⟨y,ρ,f,r,G,land,u,recourse⟩ :=
      seat.pause fee.localFit lane high real.2.2.2.2.2.1.1 real.2.1 stopped
    have shape := real.2.2.2.1
    rcases recourse with ⟨hi,cover,fresh⟩|⟨small,spent⟩
    · obtain ⟨turn',target',_,old'⟩ := fee.deep sel (p₀:=p₀) land D₀ anchors
        (liftedMask W w o₀ T t₀ G) input output action
      obtain ⟨job',angle,res',bearing⟩ := uniform sel fee.cap D₀ anchors
        (liftedMask W w o₀ T t₀ G) input output action old'.place
      have spare := B.liftedAt μ (ξ,angle) fee.localFit digit D₀ common room u hi fresh job' sample C₁ assign
      obtain ⟨l,c,win,member,phase⟩ := deliverAt seat lane bearing res'.place.places res'.offer spare
        (Int.le_refl _) (by
          rintro l e ⟨k,t,β,v,h,α,x,a₂,v₀,v₂,veto,_,rest⟩
          apply seat.lifted_ready (C₁:=C₁) (assign:=assign) (slot:=l)
            (name:=job'.call) (display:=Sheet F₀ B t₀ (path.time j))
            (z₀:=F₀.zeta t₀ (path.time j)) lane fee.depth land
          exact ⟨k,t,β,v,h,α,x,a₂,v₀,v₂,veto,rest⟩)
      obtain ⟨h₀,β,v,e,α,a₂,v₀,v₂,ink,sent⟩ := acceptAt lane land u shape cover
        (Circuit.original cover u) win.taken
      refine ⟨⟨angle,⟨turn',target',job',l,c,_,_,_,_,h₀,res',win,member,ink,sent.command,
        .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover.1,sent⟩⟩,phase,?_⟩⟩
      intro no
      obtain ⟨_,_,_,far⟩ := sent.far
      exact (no far.kind).elim
    obtain ⟨turn',target',_,old'⟩ := fee.near sel (p₀:=p₀) D₀ anchors
      (extraMask W w o₀ T t₀ origin G) input output action
    obtain ⟨job',angle,res',bearing⟩ := uniform sel fee.cap D₀ anchors
      (extraMask W w o₀ T t₀ origin G) input output action old'.place
    let bit := Rejoin.bit S R t₀ (path.time j) r G.q f
    obtain ⟨role,k,mode,spare⟩ := Rejoin.stationaryAt B μ (ξ,angle) bit fee.localFit digit D₀ tune room
      shape u small spent job' grid sample
    obtain ⟨l,c,win,member,phase⟩ := deliverAt seat lane bearing res'.place.places res'.offer spare
      (Int.le_refl _) (by
        rintro l e ⟨key,t,v,veto,_,rest⟩
        apply seat.backup_ready (role:=role) (slot:=l) (bit₀:=bit) (screen:=grid)
          (name:=job'.call) (display:=Sheet F₀ B t₀ (path.time j))
          (z₀:=F₀.zeta t₀ (path.time j)) (k₀:=k) lane fee.margin land small
        exact ⟨key,t,v,veto,rest⟩)
    obtain ⟨h₀,v,ink,label,sent⟩ := backupAt size high u mode shape land.pitch win.taken table₀ ν C₁
    refine ⟨⟨angle,⟨turn',target',job',l,c,_,_,_,_,h₀,res',win,member,ink,label,
      .inl ⟨past_key lane win.flight seat.fits member,_,sent⟩⟩,phase,?_⟩⟩
    intro _
    obtain ⟨key,t,v,veto,_,rest⟩ := win.taken
    exact Idle.stationary seat lane win.flight land (bit₀:=bit) (screen:=grid)
      (name:=job'.call) (display:=Sheet F₀ B t₀ (path.time j)) (role:=role) (slot:=l)
      (z₀:=F₀.zeta t₀ (path.time j)) (k₀:=k) ⟨key,t,v,veto,rest⟩
  let cmd := (desk F₀ B table₀ ν).calls t₀ (path.time j)
  let Q := fun l e => B.ordinaryAt μ (ξ,angle) cmd job.call (line R.letter (letters t₀))
    (plainAt T R t₀) grid (path.time j) (F₀.zeta t₀ (path.time j)) family
    (Sheet F₀ B t₀ (path.time j)) l e ∧
    B.Open (line R.letter (letters t₀)) (plainAt T R t₀) (aliveAt t₀) e
  have spare : Nonempty (D₀.Spares job.requests (line R.letter (letters t₀)) s.δ π.d γ.m Q) :=
    ⟨seats.spot,seats.separate,seats.pass,fun a =>
      ⟨seats.taken a,Classical.byContradiction (fun h => fail ⟨a,h⟩)⟩,
      seats.calibrated,seats.centers⟩
  obtain ⟨l,c,win,member,phase⟩ := deliverAt seat lane bearing res.place.places res.offer spare
    (Int.le_of_lt γ.pos) (by
      rintro l e ⟨⟨tag,v,veto,_,real,test⟩,openAt⟩
      apply seat.away_ready (slot:=l) (cmd:=cmd) (screen:=grid) (family:=family)
        (name:=job.call) (display:=Sheet F₀ B t₀ (path.time j))
        (z₀:=F₀.zeta t₀ (path.time j)) lane fee.margin
      exact ⟨⟨tag,v,veto,real,test⟩,openAt⟩)
  have reject := win.tests.2.1
  rw [←seat.fits.scale] at reject
  obtain ⟨h₀,v,ink,label,sent⟩ := ordinaryAt seat.fits high reject win.taken C₁
  refine ⟨⟨angle,⟨turn,target,job,l,c,_,_,_,_,h₀,res,win,member,ink,label,
    .inl ⟨past_key lane win.flight seat.fits member,_,sent⟩⟩,phase,?_⟩⟩
  intro _
  obtain ⟨⟨tag,v,veto,_,real,test⟩,openAt⟩ := win.taken
  exact Idle.normal seat lane win.flight (slot:=l) (cmd:=cmd) (screen:=grid)
    (family:=family) (name:=job.call) (display:=Sheet F₀ B t₀ (path.time j))
    (z₀:=F₀.zeta t₀ (path.time j)) ⟨⟨tag,v,veto,real,test⟩,openAt⟩

end
end GSH.Delivery
