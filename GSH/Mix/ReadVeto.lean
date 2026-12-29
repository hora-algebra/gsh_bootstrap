module

public import GSH.Mix.LargeList
public import GSH.Mix.Registered

@[expose] public section

/-!
Unilateral projected report vetoes. The response at each candidate gap
is computed by looking up its possible lift and displacement. A decoded
candidate need not satisfy the private-zero tests of physical lefts.
This module covers both §14.4's ordinary veto and §16.7's noncancelled
veto. The angular and fine outputs may be any functions of the actual
respective scalars, with an arbitrary failure symbol.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Carry GSH.Mix.Addresses GSH.Mix.Guards GSH.Mix.Rounding

variable {T M : Type} {a : Line} {p c F α β r t e Y d b w k : Int}
    {x y : Nat → Int} {B : Book T} {m : T → Int}
    {tag : T} {src : Option T} {cuts : T → Int → Prop}
    {read : Int → M} {out : M}

/-- The scan may be run on both singleton addresses and differences.
An ordinary right could restrict to singleton addresses alone. -/
def Inspection (a : Line) (B : Book T) (m : T → Int) (cuts : T → Int → Prop)
    (c d : Int) (read : Int → M) (out : M) :=
  ∃ h i z, B.decode d h i ∧ cuts h z ∧
    let u := z-d*a.S-d%m h
    10*(u-c)<a.P ∧ 10*(c-u)<a.P ∧ read u=out

def Reveals (a : Line) (c u : Int) :=
  ∃ used : List Int, (∀ i, i ∈ used → c≤i) ∧ a.grid u=a.action.run a.o used u

theorem accessible (yes : a.Inspection B m cuts c d read out) :
    ∃ u, a.Reveals c u ∧ read u=out := by
  obtain ⟨h,i,z,dec,gap,bounds⟩ := yes
  let u := z-d*a.S-d%m h
  have hi : 10*(c-u)<a.P := bounds.2.1
  refine ⟨u,?_,bounds.2.2⟩
  apply a.action.from_cut a.delay a.ordered
  change c-a.P≤u
  have := a.positive
  omega

/-- The actual inspection need not know the earlier left type. -/
theorem Contact.inspection (u : a.Contact p c F x y α β)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (padding : a.Padding) (small : 100*(c-p-F)<a.P)
    (later : Proposal B m t tag b) (earlier : Origin B m e src)
    (ne : some tag≠src) (inList : cuts tag k)
    (place : w=k-t*a.S-b) (near : a.NearCenter (a.center p) w)
    (scalar : ∀ i j, a.t i=a.t j → a.rem i=a.rem j → read i=read j)
    (candidate : read w=out) :
    a.Inspection B m cuts c d read out := by
  obtain ⟨decode,_,low,high,eq1,eq2,_⟩ :=
    u.noncancelled z lift same later earlier ne place near (centered padding p) small
  exact ⟨tag,src,k,decode,inList,low,high,(scalar _ _ eq1 eq2).trans candidate⟩

theorem Contact.ordinary_veto {L : Type} {P : Int → M} {Q : Int → L}
    {coarse : M} {fine : L}
    (u : a.Contact p c 0 x y α β)
    (z : a.Test p c t 0 r d Y) (padding : a.Padding)
    (small : 100*(c-p)<a.P)
    (later : Proposal B m t tag b) (inList : cuts tag k)
    (place : w=k-t*a.S-b) (near : a.NearCenter (a.center p) w)
    (matchP : P (a.t w)=P (a.t p)) (matchQ : Q (a.rem w)=Q (a.rem p))
    (mismatch : P (a.t p)=coarse ∨ Q (a.rem p)=fine) :
    a.Inspection B m cuts c d (fun w => P (a.t w)) coarse ∨
    a.Inspection B m cuts c d (fun w => Q (a.rem w)) fine := by
  have eq : (0:Int)=0*a.S := (Int.zero_mul _).symm
  have l : 100*(c-p-0)<a.P := by omega
  have origin : Origin B m 0 none := rfl
  rcases mismatch with co | fi
  · exact .inl (u.inspection z eq (unshifted a p) padding l later origin
       (by simp) inList place near (fun _ _ e _ => congrArg P e) (matchP.trans co))
  · exact .inr (u.inspection z eq (unshifted a p) padding l later origin
       (by simp) inList place near (fun _ _ _ e => congrArg Q e) (matchQ.trans fi))

/-- A large positive right surviving the displacement test must have the
same positive index as the physical earlier left. A left with zero shift
is impossible. There are no fine choices inside a positive index. -/
theorem Contact.positive_safe (u : a.Contact p c F x y α β)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S)
    (later : Proposal B m t tag b) (earlier : Origin B m e src)
    (h : T) (survives : ¬ B.largeVeto d h) :
    some h=src := by
  have sub := later.global.sub earlier.code
  rw [←(u.identify z lift).1] at sub
  exact B.large_safe survives sub

/-- The bound does not depend on the number of possible values of
the addresses, private moduli or displacements. -/
theorem per_lift {n : Nat} (a : Line) (B : Book T) (m : T → Int)
    (list : ∀ h, Small (cuts h) n) (d : Int) (read : Int → M) :
    Small (fun out => ∃ c, a.Inspection B m cuts c d read out) n := by
  by_cases ok : ∃ h i, B.decode d h i
  · obtain ⟨h,i,yes⟩ := ok
    apply ((list h).image (fun k => read (k-d*a.S-d%m h))).implies
    rintro val ⟨c,j,s,k,dec,lst,_,_,result⟩
    have eq := (B.decode_unique dec yes).1
    subst j
    exact ⟨k,lst,result⟩
  · apply Small.empty
    rintro val ⟨c,j,s,k,dec,_⟩
    exact ok ⟨j,s,dec⟩

/-- A common break and any set of actual positions with diameter below S
cost at most twice the list bound. This is used independently for the
primary and fine projections. It also gives the two spare losses when
each index determines a single position at the terminal phase. -/
theorem sweep_cost {n : Nat} (a : Line) (B : Book T) (m : T → Int)
    (list : ∀ h, Small (cuts h) n) (r : Int) (read : Int → M)
    {trial : Int → Prop} (pos : 0<a.S)
    (short : ∀ x y, trial x → trial y → x-y<a.S) :
    Small (fun out => ∃ c d, trial c ∧ Near a.S (r-c) d ∧
      a.Inspection B m cuts c d read out) (2*n) := by
  have few := two_roundings (P:=fun w => trial (r-w)) pos (by
    intro x y l h
    have := short _ _ h l
    omega)
  apply (few.bind (r:=fun d out => ∃ c, a.Inspection B m cuts c d read out)
    (fun d _ => per_lift a B m list d read)).implies
  rintro v ⟨c,d,ok,round,hit⟩
  exact ⟨d,⟨r-c,by change trial (r-(r-c));rw [show r-(r-c)=c by omega];exact ok,round⟩,c,hit⟩

theorem positive_cost (a : Line) (B : Book T) (m : T → Int) (p r : Int)
    (short : a.P<a.S) :
    Small (fun h => ∃ c e d b K, 0≤b ∧ b<a.P ∧ c=p+b+e*a.S ∧
      Lift B m e h K ∧ Near a.S (r-c) d ∧ B.largeVeto d h) 4 := by
  have pos := a.positive
  have few := two_centers (P:=fun b => 0≤b ∧ b<a.P)
    (show 0<a.S by omega) (by intro x y l h; omega) p r
  apply (B.large_cost few).implies
  rintro h ⟨c,e,d,b,K,lo,hi,place,lift,round,bad⟩
  refine ⟨d+e,d,⟨b,c,e,d,⟨lo,hi⟩,place,round,rfl⟩,?_,bad⟩
  obtain ⟨z,l,r⟩ := lift.global
  refine ⟨-z,?_⟩
  rw [Int.neg_mul]
  omega

end GSH.Mix.Mixed.Line
