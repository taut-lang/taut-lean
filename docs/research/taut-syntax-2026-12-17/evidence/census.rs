use std::{collections::BTreeMap,io::{self,BufRead},fs};
use taut_syntax::*;
#[derive(Default)]
struct Count(BTreeMap<String,usize>);
impl Count{
 fn inc(&mut self,s:&str){*self.0.entry(s.into()).or_default()+=1}
 fn add(&mut self,s:&str,v:usize){if v>0{*self.0.entry(s.into()).or_default()+=v;}}
 fn attrs(&mut self,attrs:&[Attr]){for a in attrs{self.inc(&format!("@{}",a.display_name()))}}
 fn report(self,path:&str,line:usize,kind:&str,name:&str){
  println!("{}\t{}\t{}\t{}\t{}",path,line,kind,name,self.0.into_iter().map(|(k,v)|format!("{k}={v}")).collect::<Vec<_>>().join(" "));
 }
}
impl<'a> AstVisitor<'a> for Count{
 fn visit_stmt(&mut self,s:&'a Stmt){
  match s{
   Stmt::While{invariants,decreases,..}|Stmt::For{invariants,decreases,..}=>{
    let k=if matches!(s,Stmt::While{..}){"while"}else{"for"};
    self.inc(k);self.add("invariant",invariants.len());self.add("loop_decr",decreases.is_some() as usize);
    if !invariants.is_empty(){self.inc(&format!("{k}_inv"));}
    if !invariants.is_empty()||decreases.is_some(){self.inc(&format!("{k}_annot"));}
   }
   Stmt::Ghost{proof_steps,..}=>self.inc(if proof_steps.is_some(){"proof_block"}else{"ghost_block"}),
   Stmt::Assert{proof,..}=>{self.inc("assert");if proof.is_some(){self.inc("assert_by");}}
   Stmt::Return{..}=>self.inc("return"),Stmt::Defer{..}=>self.inc("defer"),
   _=>()
  };walk_stmt(self,s)
 }
 fn visit_expr(&mut self,e:&'a Expr){
  match &e.kind{
   ExprKind::Cast{mode,..}=>self.inc(match mode{CastMode::Proved=>"as",CastMode::CheckedTrap=>"as!",CastMode::Wrapping=>"wrapping_as"}),
   ExprKind::TryCast{..}=>self.inc("as?"),ExprKind::Try(_)=>self.inc("propagate"),
   ExprKind::MatchPred{..}=>self.inc("match_pred"),
   ExprKind::Match{..}=>self.inc("match_ast"),ExprKind::If{..}=>self.inc("if_ast"),
   ExprKind::Await(_)=>self.inc("await"),ExprKind::Unsafe(_)=>self.inc("unsafe_block"),
   ExprKind::Old(_)=>self.inc("old"),ExprKind::Wrapping(_)=>self.inc("wrapping"),
   ExprKind::Quantifier{var_ty,triggers,..}=>{self.inc(if var_ty.is_some(){"typed_quant"}else{"range_quant"});self.add("triggers",triggers.len());}
   _=>()
  };walk_expr(self,e)
 }
}
fn function(path:&str, f:&FnDecl,method:bool){
 if f.is_test{return}
 let mut c=Count::default();c.attrs(&f.attrs);
 for (b,k) in [(method,"method"),(f.is_pub,"pub"),(f.is_pure,"pure"),(f.is_ghost,"ghost_fn"),(f.is_async,"async"),(f.is_unsafe,"unsafe_fn"),(f.is_comptime,"comptime_fn")]{if b{c.inc(k)}}
 c.add("inout",f.params.iter().filter(|p|p.is_inout).count());
 c.add("param_pred",f.params.iter().filter(|p|p.predicate.is_some()).count());
 c.add("type_pred",f.type_param_where.len());
 c.add("effects",f.effects.len());c.add("requires",f.requires.len());c.add("ensures",f.ensures.len());c.add("fn_decr",f.decreases.len());
 c.visit_fn_decl(f);
 c.report(path,f.span.line,"fn",&f.name)
}
fn main(){
 for s in io::stdin().lock().lines().map_while(Result::ok){
 let src=fs::read_to_string(&s).unwrap();
 let prog=match parse_with_file_id(&src,0){Ok(p)=>p,Err(e)=>{eprintln!("{}\t{}",s,e); continue}};
 println!("{}\t0\tfile\t-\tlines={}",s,src.lines().count());
 for it in &prog.items{match it{
 Item::Fn(f)=>function(&s,f,false),
 Item::Impl(m)=>{let mut c=Count::default();c.attrs(&m.attrs);c.report(&s,m.span.line,"impl","-");for f in &m.methods{function(&s,f,true)}}
 Item::Record(r)=>{let mut c=Count::default();c.attrs(&r.attrs);c.add("linear",r.is_linear as usize);c.add("ghost_record",r.is_ghost as usize);c.add("where",r.where_clauses.len());c.add("field_pred",r.fields.iter().filter(|f|f.predicate.is_some()).count());c.report(&s,r.span.line,"record",&r.name)}
 Item::TypeAlias(t)=>{let mut c=Count::default();c.attrs(&t.attrs);c.add("where",t.predicate.is_some() as usize);c.report(&s,t.span.line,if t.is_distinct{"type"}else{"alias"},&t.name)}
 Item::Interface(t)=>{let mut c=Count::default();for m in &t.methods{c.add("req",m.requires.len());c.add("post",m.ensures.len());}c.report(&s,t.span.line,"trait",&t.name)}
 _=>()
 }}
 }
}
