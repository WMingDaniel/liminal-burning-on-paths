import Init

/- Path vertices are 0,...,n-1. U = unburned, H = hidden (unburned
   and never revealed), R = still hidden just after the current reveal. -/
namespace PathGame
noncomputable section
open Classical
abbrev Region := Nat → Prop
def Sub (A B : Region) := ∀ i, A i → B i
def Valid (n : Nat) (U : Region) := ∀ i, U i → i < n
def full (n : Nat) : Region := fun i => i < n
def adj (i j : Nat) : Prop := i+1=j ∨ j+1=i
theorem flip {i j} (h : adj i j) : adj j i := Or.symm h
def count (n : Nat) (A : Region) : Nat :=
  match n with
  | 0 => 0
  | m+1 => count m A + if A m then 1 else 0

variable {n k t x y z w : Nat} {U V H R : Region}

theorem mono (h : Sub V U) : count n V ≤ count n U := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := h n
    simp only [count]
    split <;> split <;> first | omega | solve_by_elim [False.elim]

theorem strict (h : Sub V U) (a : x < n) (b : U x) (c : ¬ V x) :
    count n V + 1 ≤ count n U := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [count]
    by_cases e : x = n
    · subst x
      simp [b,c,mono (n:=n) h]
    · have := ih (by omega)
      have := h n
      split <;> split <;> first | omega | solve_by_elim [False.elim]

theorem somePt (h : 0 < count n U) : ∃ i, i < n ∧ U i := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    by_cases b : U n
    · exact ⟨n,by omega,b⟩
    simp [count,b] at h
    obtain ⟨i,hi,a⟩ := ih h
    exact ⟨i,by omega,a⟩

theorem nonePt (v : Valid n U) (h : count n U = 0) : ∀ i, ¬ U i := by
  intro i a
  have := strict (V:=fun _ => False) (fun _ f => False.elim f) (v i a) a id
  omega

theorem fullCount (n : Nat) : count n (full n) = n := by
  suffices ∀ m, m ≤ n → count m (full n) = m from this n (by omega)
  intro m
  induction m with
  | zero => simp [count]
  | succ m ih =>
    intro h
    simp [count, ih (by omega), full, show m < n by omega]

theorem unionOne (V : Region) (x n : Nat) :
    count n (fun i => V i ∨ i=x) ≤ count n V + 1 := by
  induction n with
  | zero => simp [count]
  | succ m ih =>
    by_cases e : m=x
    · subst x
      have a : count m (fun i => V i ∨ i=m) ≤ count m V := by
        suffices ∀ j, j ≤ m → count j (fun i => V i ∨ i=m) ≤ count j V from this m (Nat.le_refl _)
        intro j
        induction j with
        | zero => simp [count]
        | succ j hj =>
          intro hjm
          have := hj (by omega)
          simp only [count, show j ≠ m by omega, or_false]
          omega
      simp only [count]
      split <;> split <;> omega
    · simp only [count,e,or_false]
      omega

theorem outside (h : count n V + 1 < count n U) (x : Nat) :
    ∃ i, U i ∧ ¬ V i ∧ i ≠ x := by
  apply Classical.byContradiction
  intro bad
  have a : Sub U (fun i => V i ∨ i=x) := by
    intro i u
    by_cases b : V i
    · exact .inl b
    exact .inr (Classical.byContradiction fun c => bad ⟨i,u,b,c⟩)
  have := mono (n:=n) a
  have := unionOne V x n
  omega

theorem gain2 (v : Valid n U) (s : Sub V U)
    (a : U x) (b : U y) (d : x ≠ y) (r : ¬ V x) (q : ¬ V y) :
    count n V + 2 ≤ count n U := by
  let A : Region := fun i => V i ∨ i=x
  have p := strict (U:=A) (V:=V) (fun _ h => .inl h) (v _ a) (.inr rfl) r
  have m := strict (V:=A) (U:=U) (by rintro i (h|rfl); exact s i h; exact a)
    (v _ b) b (by simp [A,q,Ne.symm d])
  omega

theorem gain3 (v : Valid n U) (s : Sub V U)
    (a : U x) (b : U y) (c : U z) (d : x ≠ y) (e : x ≠ z) (f : y ≠ z)
    (r : ¬ V x) (q : ¬ V y) (p : ¬ V z) :
    count n V + 3 ≤ count n U := by
  let A : Region := fun i => V i ∨ i=z
  have l := strict (U:=A) (V:=V) (fun _ h => .inl h) (v _ c) (.inr rfl) p
  have m := gain2 (V:=A) v (by rintro i (h|rfl); exact s i h; exact c)
    a b d (by simp [A,r,e]) (by simp [A,q,f])
  omega

theorem edge (a : U x) (b : ¬ U y) (c : x < n) (d : y < n) :
    ∃ i j, U i ∧ ¬ U j ∧ j < n ∧ adj i j := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => contradiction
    | succ y ih =>
      by_cases h : U y
      · exact ⟨y,y+1,h,b,d,Or.inl rfl⟩
      exact ih h (by omega)
  | succ x ih =>
    by_cases h : U x
    · exact ih h b (by omega) d
    exact ⟨x+1,x,a,h,by omega,Or.inr rfl⟩

def Offer (n k : Nat) (H R : Region) : Prop :=
  Sub R H ∧ count n R = count n H - k
def live (n : Nat) (U : Region) (x : Nat) : Region := fun i =>
  U i ∧ i ≠ x ∧ ¬ adj i x ∧ ∀ j, j < n → adj i j → U j
def rest (n : Nat) (U R : Region) (x : Nat) : Region :=
  fun i => live n U x i ∧ R i

-- Win t means the minimizer can finish by round t+1, starting
-- immediately after propagation, before this round's reveal.
def Win (n k : Nat) : Nat → Region → Region → Prop
  | 0, U, _ => count n U ≤ 1
  | t+1, U, H => count n U ≤ 1 ∨
      ∀ R, Offer n k H R → ∃ x, U x ∧ ¬ R x ∧
        Win n k t (live n U x) (rest n U R x)

def Can (n k rounds : Nat) : Prop :=
  0 < rounds ∧ Win n k (rounds-1) (full n) (full n)
def Exact (n k rounds : Nat) : Prop :=
  Can n k rounds ∧ ∀ b, Can n k b → rounds ≤ b

theorem tiny (a : count n U ≤ 1) : Win n k t U H := by
  cases t with
  | zero => exact a
  | succ => exact Or.inl a

theorem subLive : Sub (live n U x) U := fun _ a => a.1
theorem validLive (v : Valid n U) : Valid n (live n U x) :=
  fun _ a => v _ a.1
theorem subRest : Sub (rest n U R x) (live n U x) := fun _ a => a.1
theorem gone : ¬ live n U x x := fun a => a.2.1 rfl
theorem near (h : adj y x) : ¬ live n U x y := fun a => a.2.2.1 h
theorem boundary (a : y < n) (b : ¬ U y) (h : adj z y) : ¬ live n U x z :=
  fun l => b (l.2.2.2 _ a h)


theorem badFront (v : Valid n U) (a : U x) (b : y < n) (c : ¬ U y)
    (sz : 3 ≤ count n U) (bad : ¬ count n (live n U x) + 3 ≤ count n U) :
    ∃ j, j < n ∧ ¬ U j ∧ adj x j := by
  obtain ⟨i,hi,li⟩ := somePt (U:=live n U x) (n:=n) (by omega)
  obtain ⟨r,f,lr,nf,hf,rf⟩ := edge li gone hi (v _ a)
  have uf := lr.2.2.2 _ hf rf
  have xf : x ≠ f := by
    intro e
    subst f
    exact lr.2.2.1 rf
  have only : ∀ z, U z → z ≠ x → ¬ live n U x z → z = f := by
    intro z uz zx nz
    apply Classical.byContradiction
    intro zf
    exact bad (gain3 v subLive a uf uz xf (Ne.symm zx) (Ne.symm zf) gone nf nz)
  obtain ⟨p,q,up,nq,hq,pq⟩ := edge a c (v _ a) b
  by_cases px : p=x
  · exact ⟨q,hq,nq,px ▸ pq⟩
  have pf := only p up px (boundary hq nq pq)
  subst p
  obtain ⟨u,j,ux,jx,hj,uj⟩ := edge (U:=fun i => i=x) (x:=x) (y:=f)
    rfl (Ne.symm xf) (v _ a) hf
  change u=x at ux
  subst u
  by_cases ju : U j
  · have jf := only j ju jx (near (flip uj))
    subst j
    have rx := lr.2.1
    have rq : r ≠ q := fun e => nq (e ▸ lr.1)
    have xq : x ≠ q := fun e => nq (e ▸ a)
    unfold adj at rf pq uj
    omega
  exact ⟨j,hj,ju,uj⟩

theorem localThree (v : Valid n U) (a : U x) (b : U y) (d : x ≠ y)
    (c : z < n) (f : ¬ U z) (sz : 3 ≤ count n U) :
    count n (live n U x) + 3 ≤ count n U ∨ count n (live n U y) + 3 ≤ count n U := by
  by_cases bx : count n (live n U x) + 3 ≤ count n U
  · exact .inl bx
  right
  apply Classical.byContradiction
  intro byy
  obtain ⟨p,hp,np,xp⟩ := badFront v a c f sz bx
  obtain ⟨q,hq,nq,yq⟩ := badFront v b c f sz byy
  have xy : ¬ live n U x y := boundary hq nq yq
  have yx : ¬ live n U y x := boundary hp np xp
  obtain ⟨i,hi,li⟩ := somePt (U:=live n U x) (n:=n) (by omega)
  obtain ⟨r,j,lr,nj,hj,rj⟩ := edge li gone hi (v _ a)
  have jr := lr.2.2.2 _ hj rj
  have jx : j ≠ x := by
    intro e
    subst j
    exact lr.2.2.1 rj
  by_cases jy : j=y
  · subst j
    have ry : r ≠ y := fun e => xy (e ▸ lr)
    exact byy (gain3 v subLive a b lr.1 d (Ne.symm lr.2.1) (Ne.symm ry) yx gone (near rj))
  exact bx (gain3 v subLive a b jr d (Ne.symm jx) (Ne.symm jy) gone xy nj)

theorem available (s : Sub H U) (o : Offer n k H R) (hk : 0 < k)
    (sz : 0 < count n U) : ∃ i, U i ∧ ¬ R i := by
  apply Classical.byContradiction
  intro h
  have su : Sub U R := fun i a => Classical.byContradiction fun b => h ⟨i,a,b⟩
  have := mono (n:=n) su
  have := mono (n:=n) s
  have := o.2
  omega

theorem twoAvail (s : Sub H U) (o : Offer n 2 H R) (sz : 2 ≤ count n U) :
    ∃ x y, U x ∧ ¬ R x ∧ U y ∧ ¬ R y ∧ x ≠ y := by
  obtain ⟨x,a,b⟩ := available s o (by decide) (by omega)
  have := mono (n:=n) s
  have := o.2
  obtain ⟨y,c,d,e⟩ := outside (n:=n) (U:=U) (V:=R) (by omega) x
  exact ⟨x,y,a,b,c,d,Ne.symm e⟩

theorem finishThree (v : Valid n U) (s : Sub H U) (hz : z < n) (fz : ¬ U z)
    (sz : count n U ≤ 3*t+1) : Win n 2 t U H := by
  induction t generalizing U H with
  | zero => exact tiny (by omega)
  | succ t ih =>
    by_cases small : count n U ≤ 1
    · exact tiny small
    right
    intro R o
    obtain ⟨x,y,a,b,c,d,e⟩ := twoAvail s o (by omega)
    have go : ∀ i, U i → ¬ R i → count n (live n U i) ≤ 3*t+1 →
        ∃ j, U j ∧ ¬ R j ∧ Win n 2 t (live n U j) (rest n U R j) := by
      intro i u r g
      exact ⟨i,u,r,ih (validLive v) subRest (fun l => fz l.1) g⟩
    by_cases big : 3 ≤ count n U
    · rcases localThree v a c e hz fz big with h|h
      · exact go x a b (by omega)
      · exact go y c d (by omega)
    have := strict (V:=live n U x) subLive (v _ a) a gone
    exact go x a b (by omega)


theorem interpolate (s : Sub V H) (lo : count n V ≤ t) (hi : t ≤ count n H) :
    ∃ R, Sub V R ∧ Sub R H ∧ count n R = t := by
  suffices ∀ d, count n V + d = t → ∃ R, Sub V R ∧ Sub R H ∧ count n R = t from
    this (t-count n V) (by omega)
  intro d
  induction d generalizing V with
  | zero =>
    intro e
    exact ⟨V,fun _ a => a,s,by omega⟩
  | succ d ih =>
    intro e
    have ex : ∃ i, i < n ∧ H i ∧ ¬ V i := by
      apply Classical.byContradiction
      intro no
      have a : ∀ j, j ≤ n → count j H ≤ count j V := by
        intro j
        induction j with
        | zero => simp [count]
        | succ j hj =>
          intro l
          have := hj (by omega)
          have h : H j → V j := fun b => Classical.byContradiction fun c => no ⟨j,by omega,b,c⟩
          simp only [count]
          split <;> split <;> first | omega | solve_by_elim [False.elim]
      have := a n (Nat.le_refl _)
      omega
    obtain ⟨x,xn,hx,vx⟩ := ex
    let W : Region := fun i => V i ∨ i=x
    have vw : Sub V W := fun _ a => .inl a
    have wh : Sub W H := by rintro i (a|rfl); exact s i a; exact hx
    have := strict vw xn (.inr rfl) vx
    have b : count n W ≤ count n V+1 := unionOne V x n
    obtain ⟨R,a,c,f⟩ := ih wh (by omega) (by omega)
    exact ⟨R,fun i u => a i (vw i u),c,f⟩

theorem tailGap {p : Nat} (l : p+k ≤ n) (h : ∀ i, p ≤ i → i < n → H i) :
    count n (fun i => H i ∧ p+k ≤ i) + k ≤ count n H := by
  let V : Region := fun i => H i ∧ p+k ≤ i
  suffices ∀ j, j ≤ n → count j V + (min j (p+k) - p) ≤ count j H by
    have := this n (Nat.le_refl _)
    rw [Nat.min_eq_right l] at this
    unfold V at this
    omega
  intro j
  induction j with
  | zero => simp [count]
  | succ j ih =>
    intro jn
    have := ih (by omega)
    have a : p ≤ j → H j := fun b => h j b (by omega)
    simp only [count, V] at *
    by_cases u : H j
    · simp [u]; split <;> omega
    · have l' : j < p := Nat.lt_of_not_ge fun b => u (a b)
      simp [u]; omega

theorem lowerAux {p : Nat} (v : Valid n U) (s : Sub H U)
    (h : ∀ i, p ≤ i → i < n → H i) (g : Win n k t U H) :
    n ≤ p + t*(k+1) + 1 := by
  induction t generalizing U H p
  all_goals have small : count n U ≤ 1 → n ≤ p + 1 := by {
    intro sz
    by_cases a : p+1 < n
    · have := gain2 (V:=fun _ => False) v (fun _ f => False.elim f)
        (s p (h p (Nat.le_refl _) (by omega))) (s (p+1) (h _ (by omega) a)) (by omega) id id
      omega
    omega }
  case zero => simpa using small g
  case succ t ih =>
    rw [Nat.succ_mul]
    by_cases l : p+k ≤ n
    · have b := tailGap l h
      obtain ⟨R,vr,rh,e⟩ := interpolate (V:=fun i => H i ∧ p+k ≤ i)
        (H:=H) (n:=n) (t:=count n H-k) (fun _ a => a.1) (by omega) (by omega)
      rcases g with g|g
      · have := small g
        omega
      obtain ⟨x,u,r,w⟩ := g R ⟨rh,e⟩
      have xp : x < p+k := by
        apply Nat.lt_of_not_ge
        intro bad
        exact r (vr _ ⟨h _ (by omega) (v _ u),bad⟩)
      have step : ∀ i, p+k+1 ≤ i → i < n → rest n U R x i := by
        intro i a b
        have hi := h i (by omega) b
        refine ⟨⟨s _ hi,by omega,by unfold adj; omega,?_⟩,vr i ⟨hi,by omega⟩⟩
        intro j jn ij
        unfold adj at ij
        exact s _ (h _ (by omega) jn)
      have res := ih (validLive v) subRest step w
      omega
    omega

theorem lower (h : Can n k t) : n ≤ (t-1)*(k+1)+1 := by
  have := lowerAux (n:=n) (p:=0) (U:=full n) (H:=full n)
    (fun _ a => a) (fun _ a => a) (fun _ _ a => a) h.2
  omega

theorem gain4 (v : Valid n U) (s : Sub V U)
    (a : U x) (b : U y) (c : U z) (l : U w)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) (i : x ≠ w) (j : y ≠ w) (m : z ≠ w)
    (r : ¬ V x) (q : ¬ V y) (p : ¬ V z) (o : ¬ V w) :
    count n V + 4 ≤ count n U := by
  let A : Region := fun i => V i ∨ i=w
  have g := strict (U:=A) (V:=V) (fun _ h => .inl h) (v _ l) (.inr rfl) o
  have h := gain3 (V:=A) v (by rintro u (h|rfl); exact s u h; exact l)
    a b c d e f (by simp [A,r,i]) (by simp [A,q,j]) (by simp [A,p,m])
  omega

theorem avoidTwo (a : count n R + 2 < count n U) (x y : Nat) :
    ∃ i, U i ∧ ¬ R i ∧ i ≠ x ∧ i ≠ y := by
  have b := unionOne R x n
  obtain ⟨i,u,c,d⟩ := outside (n:=n) (V:=fun i => R i ∨ i=x) (U:=U) (by omega) y
  exact ⟨i,u,fun h => c (.inl h),fun h => c (.inr h),d⟩

theorem intervalFour {a b : Nat} (v : Valid n U) (l : 0 < a) (r : b+1 < n)
    (big : a+3 ≤ b) (eq : ∀ i, U i ↔ a ≤ i ∧ i ≤ b)
    (u : U x) (xa : x ≠ a) (xb : x ≠ b) :
    count n (live n U x) + 4 ≤ count n U := by
  have ax := (eq x).mp u
  let j := if x=a+1 then x+1 else x-1
  have hj : a < j ∧ j < b ∧ j ≠ x ∧ adj j x := by
    unfold j adj
    split <;> omega
  exact gain4 v subLive ((eq a).mpr (by omega)) ((eq b).mpr (by omega)) u
    ((eq j).mpr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (boundary (y:=a-1) (by omega) (by rw [eq]; omega) (by unfold adj; omega))
    (boundary (y:=b+1) r (by rw [eq]; omega) (.inl rfl)) gone (near hj.2.2.2)

theorem endpointThird (hn : 10 ≤ n) (nt : n ≤ 3*t+10)
    (eq : ∀ i, U i ↔ 3 ≤ i ∧ i ≤ n-3) (s : Sub H U)
    (sz : count n U + 5 ≤ n) (hs : count n H + 6 ≤ n) :
    Win n 2 (t+1) U H := by
  have v : Valid n U := by intro i u; have := (eq i).mp u; omega
  by_cases small : count n U + 6 ≤ n
  · exact finishThree v s (z:=0) (by omega) (by rw [eq]; omega) (by omega)
  right
  intro R o
  have := o.2
  obtain ⟨x,a,b,c,d⟩ := avoidTwo (n:=n) (R:=R) (U:=U) (by omega) 3 (n-3)
  have g := intervalFour v (by omega) (by omega) (by omega) eq a c d
  exact ⟨x,a,b,finishThree (validLive v) subRest (v _ a) gone (by omega)⟩

theorem endpointSecond (hn : 10 ≤ n) (nt : n ≤ 3*t+10)
    (eq : ∀ i, U i ↔ 2 ≤ i ∧ i < n) (_s : Sub H U)
    (sz : count n U + 2 ≤ n) (hs : count n H + 3 ≤ n)
    (endpt : ¬ H (n-1)) : Win n 2 (t+2) U H := by
  have v : Valid n U := by intro i u; have := (eq i).mp u; omega
  right
  intro R o
  have g : ∀ x, ¬ live n U x 2 :=
    fun _ => boundary (y:=1) (by omega) (by rw [eq]; omega) (.inr rfl)
  have a := (eq 2).mpr (by omega)
  have b := (eq (n-1)).mpr (by omega)
  have c := (eq (n-2)).mpr (by omega)
  by_cases r : R (n-2)
  · refine ⟨n-1,b,fun h => endpt (o.1 _ h),?_⟩
    have loss := gain3 v (V:=live n U (n-1)) subLive a b c (by omega) (by omega)
      (by omega) (g _) gone (near (by unfold adj; omega))
    have hidden := strict (V:=rest n U R (n-1)) (U:=R) (fun _ h => h.2)
      (show n-2 < n by omega) r (fun h => near (by unfold adj; omega) h.1)
    have := o.2
    apply endpointThird hn nt _ subRest (by omega) (by omega)
    intro i
    constructor
    · intro l
      have := (eq i).mp l.1
      have h := l.2.1
      have h' := l.2.2.1
      have h'' : i ≠ 2 := fun e => g _ (e ▸ l)
      unfold adj at h'
      omega
    · intro h
      refine ⟨(eq i).mpr (by omega),by omega,by unfold adj; omega,?_⟩
      intro j jn ij
      unfold adj at ij
      exact (eq j).mpr (by omega)
  · refine ⟨n-2,c,r,?_⟩
    have loss := gain4 v (V:=live n U (n-2)) subLive a b c ((eq (n-3)).mpr (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (g _) (near (by unfold adj; omega)) gone (near (by unfold adj; omega))
    exact finishThree (validLive v) subRest (v _ c) gone (by omega)

theorem upperTwo {m : Nat} (hn : 2 ≤ n) (hm : n ≤ 3*m+3 ∨ (10 ≤ n ∧ n ≤ 3*m+4)) :
    Win n 2 (m+1) (full n) (full n) := by
  have v : Valid n (full n) := fun _ a => a
  right
  intro R o
  have sz := o.2
  rw [fullCount] at sz
  have size := fullCount n
  by_cases interior : ∃ i, 0 < i ∧ i+1 < n ∧ ¬ R i
  · obtain ⟨i,l,r,h⟩ := interior
    have a : full n i := by unfold full; omega
    have g := gain3 v (V:=live n (full n) i) subLive a
      (show full n (i-1) by unfold full; omega) (show full n (i+1) from r)
      (by omega) (by omega) (by omega) gone (near (by unfold adj; omega)) (near (.inr rfl))
    exact ⟨i,a,h,finishThree (validLive v) subRest (v _ a) gone (by omega)⟩
  obtain ⟨x,y,a,b,c,d,e⟩ := twoAvail (H:=full n) (U:=full n) (fun _ u => u) o (by omega)
  have ax := v x a
  have cy := v y c
  have l : ¬ (0 < x ∧ x+1 < n) := fun h => interior ⟨x,h.1,h.2,b⟩
  have r : ¬ (0 < y ∧ y+1 < n) := fun h => interior ⟨y,h.1,h.2,d⟩
  have ne : ∀ i, i=0 ∨ i=n-1 → ¬ R i := by
    intro i h ri
    have ix : i ≠ x := fun f => b (f ▸ ri)
    have iy : i ≠ y := fun f => d (f ▸ ri)
    omega
  have a0 : full n 0 := by unfold full; omega
  have a1 : full n 1 := hn
  refine ⟨0,a0,ne _ (.inl rfl),?_⟩
  have loss := gain2 v (V:=live n (full n) 0) subLive a0 a1 (by omega) gone (near (.inr rfl))
  by_cases sm : n ≤ 3*m+3
  · exact finishThree (validLive v) subRest (v _ a0) gone (by omega)
  have h1 : R 1 := Classical.byContradiction fun h => interior ⟨1,by omega,by omega,h⟩
  have hidden := strict (V:=rest n (full n) R 0) (U:=R) (fun _ h => h.2)
    (show 1 < n by omega) h1 (fun h => near (.inr rfl) h.1)
  obtain ⟨t,et⟩ : ∃ t, m=t+2 := ⟨m-2,by omega⟩
  subst m
  apply endpointSecond (by omega) (by omega) _ subRest (by omega) (by omega)
    (fun h => ne _ (.inr rfl) h.2)
  intro i
  simp only [live,full,adj]
  constructor
  · intro h; omega
  · intro h; exact ⟨by omega,by omega,by omega,fun _ j _ => j⟩


theorem pairBig (v : Valid n U) (a : U x) (b : U y) (d : x ≠ y) :
    2 ≤ count n U := by
  have := gain2 v (V:=fun _ => False) (fun _ f => False.elim f) a b d id id
  omega

theorem startLive : live n (full n) x y ↔ y < n ∧ y ≠ x ∧ ¬ adj y x := by
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,fun _ j _ => j⟩⟩

theorem four : ¬ Win 4 2 1 (full 4) (full 4) := by
  let R : Region := fun i => 1 ≤ i ∧ i ≤ 2
  have o : Offer 4 2 (full 4) R := by
    constructor
    · unfold Sub full R; omega
    · rw [fullCount]; simp [R,count]
  intro h
  rcases h with h|h
  · rw [fullCount] at h; omega
  obtain ⟨x,a,b,g⟩ := h R o
  change count 4 (live 4 (full 4) x) ≤ 1 at g
  unfold full at a
  unfold R at b
  have v : Valid 4 (live 4 (full 4) x) := validLive (fun _ u => u)
  rcases (show x=0 ∨ x=3 by omega) with e|e <;> subst x
  · have := pairBig v (x:=2) (y:=3) (by rw [startLive]; unfold adj; omega)
      (by rw [startLive]; unfold adj; omega) (by decide)
    omega
  · have := pairBig v (x:=0) (y:=1) (by rw [startLive]; unfold adj; omega)
      (by rw [startLive]; unfold adj; omega) (by decide)
    omega

theorem seven : ¬ Win 7 2 2 (full 7) (full 7) := by
  let R : Region := fun i => 1 ≤ i ∧ i ≤ 5
  have o : Offer 7 2 (full 7) R := by
    constructor
    · unfold Sub full R; omega
    · rw [fullCount]; simp [R,count]
  intro h
  rcases h with h|h
  · rw [fullCount] at h; omega
  obtain ⟨x,a,b,g⟩ := h R o
  unfold full at a
  unfold R at b
  have ends : x=0 ∨ x=6 := by omega
  let T : Region := fun i => (x=0 ∧ (i=4 ∨ i=5)) ∨ (x=6 ∧ (i=1 ∨ i=2))
  have eq : rest 7 (full 7) R x = (fun i => (x=0 ∧ 2 ≤ i ∧ i ≤ 5) ∨
      (x=6 ∧ 1 ≤ i ∧ i ≤ 4)) := by
    funext i
    apply propext
    simp only [rest,startLive,adj,R]
    omega
  have ot : Offer 7 2 (rest 7 (full 7) R x) T := by
    rw [eq]
    constructor
    · unfold Sub T; omega
    · rcases ends with e|e <;> subst x <;> simp [count,T]
  rcases g with g|g
  · have v : Valid 7 (live 7 (full 7) x) := validLive (fun _ u => u)
    have := pairBig v (x:=2) (y:=3) (by rw [startLive]; unfold adj; omega)
      (by rw [startLive]; unfold adj; omega) (by decide)
    omega
  obtain ⟨y,c,d,f⟩ := g T ot
  let W := live 7 (live 7 (full 7) x) y
  change count 7 W ≤ 1 at f
  have v : Valid 7 W := validLive (validLive (fun _ u => u))
  have mem : ∀ i, ((x=0 ∧ 3 ≤ i ∧ i ≤ 6) ∨ (x=6 ∧ i ≤ 3)) →
      (i+1 < y ∨ y+1 < i) → W i := by
    intro i u r
    simp only [W,live,full,adj]
    refine ⟨⟨by omega,by omega,by omega,fun _ j _ => j⟩,by omega,by omega,?_⟩
    intro j l p
    exact ⟨l,by omega,by omega,fun _ m _ => m⟩
  simp only [live,adj,full] at c
  unfold T at d
  have cases' : (x=0 ∧ y≤3) ∨ (x=0 ∧ y=6) ∨ (x=6 ∧ y≥3) ∨ (x=6 ∧ y=0) := by omega
  rcases cases' with h|h|h|h
  · have := pairBig v (mem 5 (by omega) (by omega)) (mem 6 (by omega) (by omega)) (by decide)
    omega
  · have := pairBig v (mem 3 (by omega) (by omega)) (mem 4 (by omega) (by omega)) (by decide)
    omega
  · have := pairBig v (mem 0 (by omega) (by omega)) (mem 1 (by omega) (by omega)) (by decide)
    omega
  · have := pairBig v (mem 2 (by omega) (by omega)) (mem 3 (by omega) (by omega)) (by decide)
    omega

-- 1 + ceil((n-1)/3), plus one at precisely 4 and 7.
def twoValue (n : Nat) : Nat := 1 + (n+1)/3 + if n=4 ∨ n=7 then 1 else 0

theorem exactTwo (hn : 0 < n) : Exact n 2 (twoValue n) := by
  unfold Exact twoValue
  split <;> constructor
  · constructor
    · omega
    rw [show 1+(n+1)/3+1-1 = (n+1)/3+1 by omega]
    exact upperTwo (by omega) (by omega)
  · intro b h
    have := lower h
    by_cases a : n=4
    · subst n
      have ne : b ≠ 2 := by intro e; subst b; exact four h.2
      omega
    have en : n=7 := by omega
    subst n
    have ne : b ≠ 3 := by intro e; subst b; exact seven h.2
    omega
  · constructor
    · omega
    by_cases a : n=1
    · exact tiny (by rw [fullCount]; omega)
    obtain ⟨m,e⟩ : ∃ m, 1+(n+1)/3-1=m+1 := ⟨(n+1)/3-1,by omega⟩
    rw [Nat.add_zero,e]
    exact upperTwo (by omega) (by omega)
  · intro b h
    have := lower h
    have := h.1
    omega

#print axioms exactTwo

-- A legal offer exists, and when a vertex survives, a legal ignition exists
-- after every offer (the terminal convention in Win).
theorem movesExist (v : Valid n U) (s : Sub H U) (hk : 0 < k) (sz : 0 < count n U) :
    (∃ R, Offer n k H R) ∧
    (∀ R, Offer n k H R → ∃ x, x < n ∧ U x ∧ ¬ R x) := by
  constructor
  · have zero : count n (fun _ => False) = 0 := by
      suffices ∀ j, count j (fun _ => False) = 0 from this n
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp [count,ih]
    obtain ⟨R,_,b,c⟩ := interpolate (V:=fun _ => False) (H:=H) (n:=n) (t:=count n H-k)
      (fun _ f => False.elim f) (by omega) (by omega)
    exact ⟨R,b,c⟩
  · intro R o
    obtain ⟨x,u,r⟩ := available s o hk sz
    exact ⟨x,v _ u,u,r⟩

#print axioms lower
#print axioms movesExist
end
end PathGame

