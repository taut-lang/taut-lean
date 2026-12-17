from collections import Counter
import csv,json,sys,pathlib
root=pathlib.Path(sys.argv[1])
rows=[]
for r in (root/'ast.tsv').read_text().splitlines():
 f,line,kind,name,data=r.split('\t')
 repo=f.split('/')[0]
 c=Counter({a:int(b) for a,b in (t.rsplit('=',1) for t in data.split())})
 rows.append((repo,f,line,kind,name,c))
def table(active):
 sn=[x for x in rows if active(x[0],x[1])]
 fs=[c for r,f,l,k,n,c in sn if k=='fn']
 d=Counter(k for r,f,l,k,n,c in sn)
 header='requires ensures param_pred type_pred'.split()
 loop='invariant loop_decr fn_decr'.split()
 proof='proof_block ghost_fn ghost_block assert_by typed_quant range_quant triggers'.split()
 def num(*keys):return sum(any(c[k] for k in keys) for c in fs)
 def flt(fn):return sum(bool(fn(c)) for c in fs)
 d['pub_fn']=num('pub');d['pub_ensures']=flt(lambda c:c['pub'] and c['ensures'])
 d['type_where']=sum(1 for r,f,l,k,n,c in sn if k=='type' and c['where'])
 d['alias_where']=sum(1 for r,f,l,k,n,c in sn if k=='alias' and c['where'])
 d['record_where']=sum(1 for r,f,l,k,n,c in sn if k=='record' and (c['where'] or c['field_pred']))
 d['linear_record']=sum(c['linear'] for r,f,l,k,n,c in sn if k=='record')
 d['mc_impl']=sum(c['@verify.model_check'] for r,f,l,k,n,c in sn if k=='impl')
 d.update({'any_signature_pred':num(*header),'loop_hint':num(*loop[:2]),'any_advanced':num(*proof),'any_annotation':num(*(header+loop+proof+['old','assert'])),'multi_inout':flt(lambda c:c['inout']>=2),'inout_ensures':flt(lambda c:c['inout'] and c['ensures']),'inout_old':flt(lambda c:c['inout'] and c['old']),'any_verify_attr':flt(lambda c:any(k.startswith('@verify.') for k in c))})
 for k in 'pure inout old effects ghost_fn requires ensures param_pred type_pred proof_block ghost_block fn_decr assert assert_by typed_quant range_quant triggers as as! as? wrapping_as match_pred wrapping propagate while for'.split()+['@verify.pin','@verify.lean','@verify.checkfree','@verify.unique_result']:
  d['fn_'+k]=num(k)
 for c in fs:
  d.update({'nodes_'+k:v for k,v in c.items()})
 return dict(d)
total={'all9':table(lambda r,f:True),'external8':table(lambda r,f:r!='taut')}
for r in sorted({r for r,*_ in rows}):total[r]=table(lambda x,f:x==r)
for k in ['std','packages','apps']:total['taut/'+k]=table(lambda r,f:f.startswith('taut/'+k+'/'))
(root/'counts.json').write_text(json.dumps(total,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
cols=['file','fn','pub_fn','pub_ensures','any_signature_pred','fn_requires','fn_param_pred','fn_ensures','fn_inout','inout_ensures','inout_old','nodes_while','nodes_while_annot','nodes_for','nodes_for_annot','any_advanced','fn_assert','fn_ghost_fn','fn_proof_block','any_verify_attr','type','type_where','alias','alias_where','record','record_where','linear_record','mc_impl']
with (root/'summary.csv').open('w') as out:
 w=csv.writer(out);w.writerow(['group']+cols)
 for name,d in total.items():w.writerow([name]+[d.get(k,0) for k in cols])
