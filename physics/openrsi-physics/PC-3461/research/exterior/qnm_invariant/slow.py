from contours import ring
import sys,csv
if __name__=='__main__':
    j=int(sys.argv[1])
    writer=None
    for level,low,high in [(10,1.e-6,1.e-5),(11,1.e-7,1.e-6),(13,1.e-8,1.e-7)]:
        for r in ring(level,10,j,low,high,steps=16,arc=6,scale=3.6,fix=.5,degree=20):
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                writer.writeheader()
            writer.writerow(r)
            sys.stdout.flush()
