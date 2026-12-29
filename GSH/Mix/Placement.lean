module

public import GSH.Mix.GuardSweep

@[expose] public section

/-!
True candidates with arbitrary nominal displacements and right witnesses.
The right witness at a terminal need not agree with the proposed left.
The proof of uniqueness thus uses only its own arithmetic, including
the provisional tile. The candidate's displacement may depend on the
individual realization of the lifted tag.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Carry GSH.Mix.Tiles GSH.Mix.Addresses GSH.Mix.Guards GSH.Mix.Rounding

variable {P T I L : Type} {a : Line}
    {p c F J α β r t e Y d b w k q : Int} {x y : Nat → Int}
    {B : Book T} {m : T → Int} {tag : T} {src : Option T}

def RightAt (a : Line) (book : Register L a.N k) (c : Int) (h : L) : Prop :=
  ∃ (y : Nat → Int) (β z η : Int),
    Signed a.c y a.m ∧ -a.N<val a.c y a.m ∧ val a.c y a.m<a.N ∧
    c-a.P≤z ∧ z≤c ∧ Angular.Bit η ∧ Angular.Signed a.D β ∧
    val a.c y a.m*a.D+β=top a.P a.grid z-1-c+η*a.D ∧ book.used h (val a.c y a.m)

theorem Contact.right_at (u : a.Contact p c F x y α β)
    (book : Register L a.N k) {h : L} (tag : book.used h (val a.c y a.m)) :
    a.RightAt book c h :=
  ⟨y,β,u.z,u.mode,u.right,u.bounded.1,u.bounded.2,u.near.1,u.near.2,u.arms.bit,
    u.arms.rb,u.arms.right,tag⟩

theorem RightAt.embed {book : Register L a.N k} {h : L}
    (yes : a.RightAt book c h) :
    ∃ y β, Nonempty (a.Contact c c 0 (fun _ => 0) y 0 β) ∧ book.used h (val a.c y a.m) := by
  obtain ⟨y,β,z,η,s,lo,hi,z1,z2,bit,sig,eq,used⟩ := yes
  have zero : val a.c (fun _ => 0) a.m=0 := by
    have h := value_merge a.c [] a.m
    simpa [merge] using h
  have d := a.pos
  have pp := a.positive
  refine ⟨y,β,⟨?_,s,?_,⟨lo,hi⟩,z,⟨z1,z2⟩,η,⟨⟨by omega,d⟩,sig,bit,?_,eq⟩⟩,used⟩
  · intro i hi
    have := a.c.bnd i
    change -a.c.b i<0 ∧ 0<a.c.b i
    omega
  · simpa [zero] using pp
  · simp [zero]

theorem Contact.only_right (u : a.Contact p c F x y α β)
    (book : Register L a.N k) (sep : 4≤k) {h : L}
    (active : book.used h (val a.c y a.m)) :
    ∀ j, a.RightAt book c j ↔ j=h := by
  intro j
  constructor
  · intro rhs
    obtain ⟨g,b,⟨v⟩,name⟩ := rhs.embed
    exact book.sep _ _ _ _ name active ((v.exact_right u (Int.dvd_refl a.D) rfl).1.mono sep)
  · exact fun e => e.symm ▸ u.right_at book active

theorem proposal_unique {f : T} {v : Int}
    (actual : Lift B m t tag b)
    (seen : Proposal B m t f v) : f=tag ∧ v=b := by
  have eq := B.injective (i:=some tag) (seen.global.symm.trans actual.global)
  have id := Option.some.inj eq
  exact ⟨id,by rw [←seen.localRead,id,actual.localRead]⟩

theorem Contact.recover (u : a.Contact p c (e*a.S) x y α β)
    (sweep : a.K+3*a.H≤Y)
    (long : 1000*Y<a.S) (short : 0≤r-c ∧ r-c<100*Y)
    (rounded : Near a.S (r-a.j p) t) (pos : 0<e)
    (actual : Lift B m e tag (val a.c x a.m*a.D+α)) :
    0<t ∧ t=e ∧ -(300*Y)≤r-a.j p-t*a.S ∧ r-a.j p-t*a.S≤300*Y ∧
    -(2*a.K)≤a.j p+t*a.S-c ∧ a.j p+t*a.S-c≤2*a.K ∧
    ∀ h w, Proposal B m t h w ↔ h=tag ∧ w=val a.c x a.m*a.D+α := by
  have pp := a.positive
  have distance := u.distance_to_j
  have ys := sweep
  unfold K H at ys
  have err : Exact a.S (r-a.j p) e := by unfold Exact;omega
  have eq := rounded.identify (by omega) err
  subst t
  have hh : 3*a.H≤a.K := by unfold K H;omega
  refine ⟨pos,rfl,by omega,by omega,by omega,by omega,?_⟩
  intro h w
  exact ⟨proposal_unique actual, by rintro ⟨rfl,rfl⟩;exact actual.toProposal⟩

/-- The same proof gives the tighter large-period bound at 4d. -/
theorem Contact.large_recover (u : a.Contact p c (e*a.S) x y α β)
    (sweep : a.K+3*a.H≤d) (long : 10*d<a.S)
    (short : 0≤r-c ∧ r-c<2*d)
    (rounded : Near a.S (r-a.j p) t) :
    t=e ∧ -(4*d)≤r-a.j p-t*a.S ∧ r-a.j p-t*a.S≤4*d := by
  have pp := a.positive
  have distance := u.distance_to_j
  have ys := sweep
  unfold K H at ys
  have eq := rounded.identify (by omega)
    (show Exact a.S (r-a.j p) e by unfold Exact;omega)
  subst t
  omega

/-- Candidate conditions which locate an actual native right. -/
def GapTest (a : Line) (p J b q r phase : Int) (report : Int → P) (c : Int) :=
  c%q=phase ∧ 0≤r-c ∧ r-c<q ∧
  a.NearCenter (a.center p) (c-J-b) ∧ report (a.t (c-J-b))=report (a.t p)

theorem Contact.native_gap (u : a.Contact p c J x y α β)
    (pad : a.Padding) (short : 0≤r-c ∧ r-c<q)
    (book : Register L a.N k) (sep : 4≤k) {h : L}
    (active : book.used h (val a.c y a.m)) (report : Int → P) :
    let b := val a.c x a.m*a.D+α
    ∀ z j, a.GapTest p J b q r (c%q) report z ∧ a.RightAt book z j ↔ z=c ∧ j=h := by
  let b := val a.c x a.m*a.D+α
  have eq : c-J-b=p := by unfold b;have := u.placement;omega
  intro _ z j
  constructor
  · rintro ⟨⟨phase,lo,hi,_⟩,name⟩
    have id := Period.band_unique phase (by omega)
    exact ⟨id,(u.only_right book sep active j).mp (id ▸ name)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨rfl,short.1,short.2,by rw [eq];exact true_near pad p,
      by rw [eq]⟩,u.right_at book active⟩

theorem Contact.deep_gap (u : a.Contact p c J x y α β)
    (pad : a.Padding) (sweep : a.P≤Y)
    (deep : 10*Y≤r-c) (period : q≤Y) {phase : Int} {report : Int → P} :
    ¬ a.GapTest p J (val a.c x a.m*a.D+α) q r phase report w := by
  rintro ⟨_,l,h,near,_⟩
  have nominal := u.placement
  have bound := centered pad p
  unfold NearCenter at near
  omega

/-- Under the deep-or-unshifted premise, the only possible competing
small-period terminal must be at a strictly later lift. -/
theorem Guard.earlier_shift (A : Guard a P T I) {ori : Int} {report : Int → L}
    (u : a.Contact p c (e*a.S) x y α β) (pad : a.Padding)
    (sweep : a.K+3*a.H≤Y) (long : 1000*Y<a.S)
    (close : -(300*Y)≤r-a.j p-t*a.S ∧ r-a.j p-t*a.S≤300*Y)
    (period : q≤Y) (pos : 0<t)
    (context : e=0 ∨ 10*Y≤r-c)
    (atSame : e=t → A.Positive x ori ∧ y A.o=0 ∧
      b=val a.c x a.m*a.D+α)
    (candidate : (∃ out, A.Foreign p (t*a.S) ori out) ∨
      (A.Native p (t*a.S) ori ∧ a.GapTest p (t*a.S) b q r d
        report w)) : e<t := by
  have pp := a.positive
  have size := sweep
  unfold K H at size
  rcases context with zero|deep
  · omega
  have le := no_later close u.distance_to_j (by omega) (by omega)
  by_cases eq : e=t
  · obtain ⟨left,right,shift⟩ := atSame eq
    rw [←eq,shift] at candidate
    rcases candidate with ⟨_,f⟩|⟨_,n⟩
    · exact (A.deep u left right _ f).elim
    · exact (u.deep_gap pad (by omega) deep period n).elim
  · omega

end GSH.Mix.Mixed.Line
