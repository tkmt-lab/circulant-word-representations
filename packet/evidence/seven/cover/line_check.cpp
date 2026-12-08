// Input rows describe steps a*y+c/h on a circle, with y of arbitrary order.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;

int mod(int a,int n){return (a%n+n)%n;}
struct Step {int a,c,z;}; // free, torsion, forward displacement
struct Cycles {
    int h,D;
    vector<Step> edge;
    vector<int> path;
    bool adjacent(int a,int c) const {
        for(auto e:edge) if(e.a==a && e.c==mod(c,h)) return true;
        return false;
    }
    bool chords(int i,int a,int c,int taken) const {
        if(i==(int)path.size()){
            return taken==0 || taken==i || adjacent(a,c);
        }
        Step e=edge[path[i]];
        return chords(i+1,a,c,taken) && chords(i+1,a+e.a,c+e.c,taken+1);
    }
    bool visit(int start,int z,int a,int c){
        if(z==D){
            return path.size()<4 || a!=0 || mod(c,h)!=0 || chords(0,0,0,0);
        }
        for(int i=start;i<(int)edge.size();++i){
            Step e=edge[i];
            if(e.z+z>D) continue;
            path.push_back(i);
            bool ok=visit(i,z+e.z,a+e.a,c+e.c);
            path.pop_back();
            if(!ok) return false;
        }
        return true;
    }
    void add(int a,int c,int z){
        edge.push_back({a,mod(c,h),z});
    }
};
using Triple=array<int,3>;
using Rows=array<pair<int,int>,3>;

int certification_bound(int h,const Rows& rows,int& used_mode,int& center_u,int& center_p){
    int D=lcm(384,h), best=1000000;
    for(int mode: {4,6,8,12}){
        // mode 4 uses the closed quarter band with at most one fixed quarter step.
        for(int u=1;u<h;u+=2) for(int p=0;p<D;++p){
            if(gcd(u,h)!=1 && mode==4) continue;
            int bound=0,max_a=0;
            Cycles graph{h,D,{},{}};
            bool ok=true;
            for(auto [a,c]:rows){
                int z=mod(a*p+c*u*(D/h),D);
                int slack=mode*min(z,D-z)-D;
                if(slack<0 || (a && !slack)){
                    ok=false;
                    break;
                }
                if(a){
                    bound=max(bound,mode*D*a/(2*slack));
                    max_a=max(max_a,a);
                }
                if(mode!=4){
                    graph.add(a,c,z);
                    graph.add(-a,-c,D-z);
                }
            }
            if(!ok) continue;
            if(mode!=4) bound=max(bound,mode*max_a);
            if(bound>=best) continue;
            if(mode!=4){
                graph.add(0,h/2,D/2);
                if(!graph.visit(0,0,0,0)) continue;
            }
            best=bound;
            center_u=u;
            center_p=p;
        }
        if(best!=1000000){ used_mode=mode; return best; }
    }
    return -1;
}

int finite_order(int n,Triple t){
    vector<int> ks;
    for(int k=1;k<n;k+=2){
        int lo=n/2;
        for(int s:t){
            int z=k*s%n;
            lo=min(lo,min(z,n-z));
        }
        if(4*lo>n) return k;
        if(8*lo>=n) ks.push_back(k);
    }
    for(int k:ks){
        Cycles graph{n,n,{},{}};
        for(int s:t){
            int z=k*s%n;
            graph.add(0,s,z);
            graph.add(0,-s,n-z);
        }
        graph.add(0,n/2,n/2);
        if(graph.visit(0,0,0,0)) return k;
    }
    return 0; // remaining cases go to the full original-vertex verifier
}

// Replay every positive finite certificate via increasing paths from vertex 0.
bool reachable_check(int n,Triple t,int k){
    vector<int> steps={n/2}, queue={0};
    for(int s:t){
        steps.push_back(s);
        steps.push_back(n-s);
    }
    vector<char> seen(n),adjacent(n);
    for(int s:steps){
        adjacent[s]=1;
        if(k*s%n==0) return false;
    }
    seen[0]=1;
    for(size_t i=0;i<queue.size();++i){
        int x=queue[i];
        for(int s:steps){
            int y=(x+s)%n;
            if(!seen[y] && k*x%n<k*y%n){
                seen[y]=1;
                queue.push_back(y);
            }
        }
    }
    for(int x=1;x<n;++x) if(seen[x] && seen[n-x] && !adjacent[x]) return false;
    return true;
}

int main(){
    int h;
    Rows rows;
    set<pair<int,Triple>> residual;
    long long cells=0,tested=0;
    int lines=0,worst=0,max_n=0;
    map<int,int> modes;
    long long replayed=0;
    long long boundary_tests=0,large_tests=0;
    while(cin>>h){
        for(auto &[a,c]:rows) if(!(cin>>a>>c)) throw runtime_error("short row");
        int mode=0,u=0,p=0;
        int b=certification_bound(h,rows,mode,u,p);
        if(b<0){
            cout<<"NO PATCH "<<h;
            for(auto [a,c]:rows) cout<<" "<<a<<" "<<c;
            cout<<endl;
            return 2;
        }
        if(mode!=4){
            cout<<"path-check H "<<h<<" rows";
            for(auto [a,c]:rows) cout<<" ("<<a<<","<<c<<")";
            cout<<" mode "<<mode<<" u "<<u<<" center "<<p<<"/"<<lcm(384,h)<<" d-bound "<<b<<"\n";
        }
        ++modes[mode];
        ++lines;
        worst=max(worst,b);
        // Test the selected centre on z=1/(H*d) beyond the finite part.
        for(int d: {b+1,b+212}){
            int n=h*d;
            Triple t;
            for(int i=0;i<3;++i){
                auto [a,c]=rows[i];
                int s=mod(a+c*d,n);
                t[i]=min(s,n-s);
            }
            sort(t.begin(),t.end());
            if(n<8 || t[0]==0 || t[2]>=n/2 || t[0]==t[1] || t[1]==t[2]) continue;
            if(t[0]+t[1]==n/2 || t[0]+t[2]==n/2 || t[1]+t[2]==n/2) continue;
            if(gcd(gcd(n/2,t[0]),gcd(t[1],t[2]))!=1) continue;
            long long best_distance=1LL<<60;
            int chosen=0,D=lcm(384,h);
            for(int k=u;k<n;k+=h){
                long long diff=abs(1LL*D*k-1LL*n*p);
                long long distance=min(diff,1LL*n*D-diff);
                if(distance<best_distance){best_distance=distance;chosen=k;}
            }
            for(int s:t){
                int z=1LL*chosen*s%n;
                if(mode*min(z,n-z)<n) throw runtime_error("centre outside certified interval");
            }
            if(!reachable_check(n,t,chosen)) throw runtime_error("line boundary replay failed");
            if(d==b+1) ++boundary_tests; else ++large_tests;
        }
        for(int d=1;d<=b;++d){
            int n=h*d;
            if(n<8) continue;
            for(int p=0;p<h;++p){
                if(gcd(gcd(p,h),d)>1) continue;
                int lift=p;
                while(gcd(lift,d)>1) lift+=h;
                Triple t;
                for(int i=0;i<3;++i){
                    auto [a,c]=rows[i];
                    int s=mod(a*lift+c*d,n);
                    t[i]=min(s,n-s);
                }
                sort(t.begin(),t.end());
                if(t[0]==0 || t[2]>=n/2 || t[0]==t[1] || t[1]==t[2]) continue;
                if(t[0]+t[1]==n/2 || t[0]+t[2]==n/2 || t[1]+t[2]==n/2) continue;
                if(gcd(gcd(n/2,t[0]),gcd(t[1],t[2]))!=1) continue;
                ++tested;
                max_n=max(max_n,n);
                int k=finite_order(n,t);
                if(k){
                    if(!reachable_check(n,t,k)) throw runtime_error("finite certificate failed replay");
                    ++replayed;
                } else {
                    Triple canon=t;
                    for(int k=1;k<n;k+=2) if(gcd(k,n)==1){
                        Triple image=t;
                        for(auto &s:image){s=k*s%n;s=min(s,n-s);}
                        sort(image.begin(),image.end());
                        canon=min(canon,image);
                    }
                    residual.insert({n,canon});
                }
            }
            ++cells;
        }
    }
    for(auto [mode,count]:modes) cout<<"mode "<<mode<<" lines "<<count<<"\n";
    cout<<"centre replay d=b+1 "<<boundary_tests<<" d=b+212 "<<large_tests<<"\n";
    cout<<"replayed "<<replayed<<"\n";
    cout<<"lines "<<lines<<" d-cells "<<cells<<" tests "<<tested<<" max-d "<<worst<<" max-N "<<max_n<<"\n";
    for(auto [n,t]:residual) cout<<"residual "<<n<<" "<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
}
