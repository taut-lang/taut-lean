"""Write the isolated syntax samples into a specified directory. Python 3.10+."""
from pathlib import Path
import sys
out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
def case(name,src):
 (out/(name+'.taut')).write_text(src.strip()+'\n')
slot='pub type Slot = Int where 0 <= self && self < 16\n'
raw='''pub pure fn twice(i Slot) Int
    ensures result >= 0 && result < 32
{
    i.raw() * 2
}'''
case('01_nominal',slot+raw)
case('02_alias',slot.replace('type','alias')+raw.replace('i.raw()','i'))
case('03_param',raw.replace('i Slot','i Int where 0 <= self && self < 16').replace('i.raw()','i'))
case('04_pre',raw.replace('i Slot) Int','i Int) Int\n    requires 0 <= i && i < 16').replace('i.raw()','i'))
case('05_raw',raw.replace('i Slot','i Int').replace('i.raw()','i'))
case('06_wrong_id',slot+slot.replace('Slot','Other')+raw+'\npub pure fn client(i Other) Int { twice(i) }')
case('07_bad_constructor',slot+'pub pure fn create() Slot { Slot.from(16) }')
case('08_guard',slot+raw+'''
pub pure fn parse(i Int) Int {
    let s = match Slot.try_from(i) {
        Some(v) => v
        None => return -1
    }
    twice(s)
}
''')
case('09_coalesce',slot+raw+'''
pub pure fn parse(i Int) Int {
    let s = Slot.try_from(i) ?? return -1
    twice(s)
}
''')
case('10_match',slot+raw+'''
pub pure fn parse(i Int) Int {
    Slot.try_from(i)??.raw() ?? -1
}
'''.replace('Slot.try_from(i)??.raw() ?? -1','Slot.try_from(i).match { Some(s) => twice(s), None => -1 }'))
for n,meth,ret,pre in [('11_proved','as','UInt8','requires x >= 0 && x < 256'),('12_unproved','as','UInt8',''),('13_option','as?','Option[UInt8]',''),('14_trap','as!','UInt8',''),('15_wrap','wrapping_as','UInt8',''),('16_redundant','as?','Option[UInt8]','requires x >= 0 && x < 256')]:
 case(n,'import std.verify\n\n@verify.checkfree\npub pure fn byte_value(x Int) '+ret+'\n    '+pre+'\n{\n    x.'+meth+'(UInt8)\n}')
record='''pub record Pool {
    free Int
    used Int
    where self.free >= 0 && self.used >= 0 && self.free + self.used == 16
}
'''
move='''impl Pool {
    pub fn reserve(inout self)
        requires self.free > 0
    {
        self.free -= 1
        self.used += 1
    }
}'''
case('17_restore',record+move)
case('18_unbalanced',record+move.replace('self.used += 1','return'))
case('19_nochange',record+move.replace('self.free -= 1','').replace('self.used += 1',''))
post=move.replace('requires self.free > 0','requires self.free > 0\n        ensures self.used == old(self.used) + 1')
case('20_old',record+post)
case('21_old_negative',record+post.replace('self.free -= 1','').replace('self.used += 1',''))
base='''pub record Counter {
    n Int
    id Int
}
pub fn inc(inout c Counter)
    requires c.n >= 0 && c.n < 100
{
    c.n += 1
}
'''
caller='''pub fn call_inc(inout c Counter)
    requires c.n >= 0 && c.n < 100
    ensures c.id == old(c.id)
{
    inc(c)
}'''
delta=caller.replace('c.id == old(c.id)','c.n == old(c.n) + 1')
basepost=base.replace('c.n < 100','c.n < 100\n    ensures c.n == old(c.n) + 1')
case('22_frame',base+caller)
case('23_frame_negative',base.replace('c.n += 1','c.n += 1\n    c.id = 0')+caller)
case('24_implicit',base+delta)
case('25_explicit',basepost+delta)
case('26_explicit_negative',basepost.replace('c.n += 1','c.n += 2')+delta)
linear='''@linear
pub record Ticket {
    id Int
}
pub fn publish(t Ticket) Int { t.id }
pub fn send(t Ticket) Int {
    publish(t)
}'''
case('39_ticket_field', linear)
linear=linear.replace('pub fn publish(t Ticket) Int { t.id }','impl Ticket { pub fn publish(self) Int { self.id } }').replace('publish(t)','t.publish()')
case('27_ticket',linear)
case('28_ticket_drop',linear.replace('    t.publish()','    0'))
case('29_ticket_reuse',linear.replace('    t.publish()','    discard t.publish()\n    t.publish()'))
loop='''pub pure fn twice(n Int) Int
    requires n >= 0 && n <= 100
    ensures result == n * 2
{
    var i = 0
    var acc = 0
    while i < n {
        i += 1
        acc += 2
    }
    acc
}'''
case('30_loop',loop)
case('31_loop_hints',loop.replace('i < n {','i < n\n        invariant i >= 0 && i <= n\n        invariant acc == 2 * i\n        decreases n - i\n    {'))
case('32_loop_bad',loop.replace('acc += 2','acc += 1'))
weak='''import std.verify
@verify.unique_result
pub pure fn choose(n Int) Int
    requires n > 1
    ensures 0 <= result && result < n
{
    0
}'''
case('33_unique_weak',weak)
case('34_unique_wrong',weak.replace('0 <= result && result < n','result == 0'))
case('35_relational',weak.replace('@verify.unique_result',''))
case('36_short_return',slot+raw+'''
pub pure fn parse(i Int) Int {
    match Slot.try_from(i) {
        Some(v) => twice(v)
        None => -1
    }
}
''')
case('37_pure_helper','''fn in_range(x Int) Bool { x >= 0 && x < 16 }
pub pure fn twice(i Int) Int
    requires in_range(i)
    ensures result >= 0 && result < 32
{
    i * 2
}''')
case('38_helper_negative','''fn in_range(x Int) Bool { x >= 0 && x <= 16 }
pub pure fn twice(i Int) Int
    requires in_range(i)
    ensures result >= 0 && result < 32
{
    i * 2
}''')
case('40_private',base.replace('pub fn inc','fn inc')+delta)
case('41_typed_option',slot+raw+'''
pub pure fn parse(i Int) Option[Int] {
    let s = Slot.try_from(i)?
    Some(twice(s))
}
''')
case('42_alias_mix','''pub alias Slot = Int where 0 <= self && self < 16
pub alias Other = Int where 0 <= self && self < 16
pub pure fn twice(i Slot) Int { i * 2 }
pub pure fn client(i Other) Int { twice(i) }
''')
case('43_state_law',record+move.replace('requires self.free > 0','requires self.free > 0\n        ensures self.used == old(self.used) + 1\n        ensures self.free == old(self.free) - 1'))
case('44_chained_option',slot+'''
pub pure fn index_or_default(i Int) Int {
    Slot.try_from(i)??.raw() ?? -1
}
''')
case('45_wrap_negative','''pub pure fn truncate(n Int) UInt8
    requires n == 256
    ensures result == 0u8
{
    n.wrapping_as(UInt8)
}
''')
case('46_double_inc',base+delta.replace('inc(c)','inc(c)\n    inc(c)'))
case('47_inline',base.split('pub fn inc')[0]+delta.replace('inc(c)','c.n += 1'))
case('48_opaque','''import std.verify
@verify.opaque
pub pure fn twice(n Int) Int
    requires n >= 0 && n < 16
    ensures result == n * 2
{
    n * 2
}
pub pure fn apply(x Int) Int
    requires x >= 0 && x < 16
    ensures result < 32
{
    twice(x)
}''')
case('49_const_match','''pub const LIMIT Int = 15
pub pure fn is_slot(i Int) Bool
    ensures result == (0 <= i && i <= LIMIT)
{
    i.match(0..=LIMIT)
}''')
case('50_postfix','''pub enum Mode { First Second }
pub pure fn yes(x Mode) Bool
    ensures result == x.match(First)
{
    x.match {
        First => true
        Second => false
    }
}
''')
def source(name):
 return (out/(name+'.taut')).read_text()
case('51_mark_pure',source('37_pure_helper').replace('fn in_range','pure fn in_range'))
case('52_public_pure',source('37_pure_helper').replace('fn in_range','pub pure fn in_range'))
case('53_prefix',source('50_postfix').replace('x.match {','match x {'))
case('54_lean_hint','import std.verify\n\n@verify.lean(by = "omega")\n'+source('04_pre'))
case('55_inline_slot',source('49_const_match').replace('i.match(0..=LIMIT)','0 <= i && i <= LIMIT'))
case('56_tactics','''import std.proof
pub fn add_zero_right(n Int)
    ensures n + 0 == n
{
    by {
        intro n
        induction n
        refl
        rewrite ih
        refl
    }
}''')
hof='''pub pure fn apply_checked(
    x Int,
    f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0
) Int
    requires x >= 0 && x <= 1000
    ensures result >= 0
{
    f(x)
}
pub pure fn client(v Int) Int
    requires v >= 0 && v <= 1000
    ensures result >= 0
{
    let bias = 5
    apply_checked(v, |n| n + bias)
}'''
case('57_callback',hof)
case('58_callback_bad',hof.replace('n + bias','n - bias'))
case('59_unchecked',source('14_trap').replace('@verify.checkfree',''))
case('60_checkfree',source('11_proved').replace('x.as(UInt8)','x.as!(UInt8)'))
s=source('09_coalesce')
for nm,repl in [('61_block_exit','Slot.try_from(i) ?? { return -1 }'), ('62_match_exit','Slot.try_from(i).match { Some(x) => x, None => return -1 }'),('63_as_opt','i.as?(Slot).match { Some(x) => x, None => return -1 }'),('64_opt_exit','i.as?(Slot) ?? { return -1 }')]:
 case(nm,s.replace('Slot.try_from(i) ?? return -1',repl))
case('65_let_else',s.replace('let s = Slot.try_from(i) ?? return -1','let Some(s) = i.as?(Slot) else { return -1 }'))
case('66_fallthrough',source('65_let_else').replace('{ return -1 }','{ -1 }'))
