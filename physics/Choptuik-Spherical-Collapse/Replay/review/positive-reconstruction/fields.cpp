// Use the earlier independent Bernstein enclosure for one 9-node polynomial.
// A job explicitly names all nine files and all requested restrictions.
#define main unused_negative_range_driver
#include "../negative-independent/ranges.cpp"
#undef main
#include <fstream>
#include <mutex>
#include <map>

struct Job {
    int n,sub;
    vector<File> source;
    struct Target { int fd,p,d; long long offset; };
    vector<Target> write;
};
int main(int argc,char** argv){
    try {
        require(argc==5,"raw root, destination, jobs file, workers");
        const File root=argv[1],out=argv[2];
        int workers=stoi(argv[4]);
        require(0<workers && workers<=64,"workers");
        ifstream in(argv[3]);
        vector<Job> jobs;
        map<string,int> fd;
        int n,s,k;
        while(in>>n>>s>>k){
            require(k>0 && k<=48,"target count");
            Job a{n,s};
            for(int i=0;i<9;i++){
                string name;in>>name;a.source.push_back(root/name);
            }
            for(int i=0;i<k;i++){
                string key;int p,d; long long step;
                in>>key>>p>>d>>step;
                require(in.good() && step>=0 && step<=50000 && d>0,"row");
                if (!fd.count(key))fd[key]=open((out/(key+".bin")).c_str(),O_CREAT|O_EXCL|O_WRONLY,0644);
                require(fd[key]>=0,"range file "+key);
                a.write.push_back({fd[key],p,d,step*n*14*8});
            }
            jobs.push_back(a);
        }
        require(in.eof()&&!jobs.empty(),"empty job list");
        atomic<int> next=0;
        vector<thread> team;
        for(int j=0;j<workers;j++)team.emplace_back([&]{
            map<pair<int,int>,Grid> grids;
            int i;
            while((i=next++)<int(jobs.size())){
                fp_check();
                const Job& a=jobs[i];
                auto id=make_pair(a.n,a.sub);
                if(!grids.count(id))grids.try_emplace(id,a.n,a.sub,17,193);
                const auto& g=grids.at(id);
                Proposal sample(17,193,9);
                for(int h=0;h<9;h++)sample.read(h,a.source[h]);
                vector<Matrix> mats;
                for(auto v:a.write)mats.push_back(weights(v.p,v.d));
                vector<V> data(a.write.size(),V(14*a.sub*a.n));
                for(int f=0;f<7;f++){
                    Field field(g,sample,f);
                    for(size_t b=0;b<mats.size();++b)field.bounds(g,mats[b],data[b],f);
                }
                fp_check();
                for(size_t b=0;b<data.size();++b){
                    auto target=a.write[b];
                    auto& z=data[b];
                    for(size_t h=0;h<z.size();h+=2)require(z[h]<=z[h+1] &&
                        abs(z[h])<1e25 && abs(z[h+1])<1e25,"endpoint");
                    size_t bytes=8*z.size();
                    require(pwrite(target.fd,z.data(),bytes,target.offset)==ssize_t(bytes),"write");
                }
                if((i+1)%500==0)cout<<"generated chart "<<i+1<<endl;
            }
        });
        for(auto& th:team)th.join();
        for(auto& [file,num]:fd)require(close(num)==0,"flush");
        cout<<"PASS field generation "<<jobs.size()<<" charts "<<fd.size()<<" ranges"<<endl;
        return 0;
    }catch(const exception& e){cerr<<e.what()<<endl;return 1;}
}
